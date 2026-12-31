import PencilBranchTaylor

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

theorem domain : IsDomain ℂ⟦X⟧ := by
  have least (x : ℂ⟦X⟧) (hx : x ≠ 0) :
      ∃ i, coeff ℂ i x ≠ 0 ∧ ∀ j < i, coeff ℂ j x = 0 := by
    have h : ∃ n, coeff ℂ n x ≠ 0 := by
      by_contra! h
      exact hx (PowerSeries.ext fun n => (h n).trans (map_zero _).symm)
    exact ⟨Nat.find h,Nat.find_spec h,fun _ e => not_ne_iff.mp (Nat.find_min h e)⟩
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨?_⟩
  intro x y h
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := least x hn.1
  obtain ⟨j,hj,hj'⟩ := least y hn.2
  have he := congrArg (coeff ℂ (i+j)) h
  rw [map_zero,coeff_mul,Finset.sum_eq_single (i,j)] at he
  · exact mul_ne_zero hi hj he
  · rintro ⟨k,l⟩ hkl hne
    rw [Finset.mem_antidiagonal] at hkl
    change k + l = i+j at hkl
    by_cases hk : k < i
    · exact mul_eq_zero.mpr (.inl (hi' k hk))
    by_cases hl : l < j
    · exact mul_eq_zero.mpr (.inr (hj' l hl))
    exact False.elim (hne (Prod.ext (by dsimp;omega) (by dsimp;omega)))
  · exact fun h => False.elim (h (Finset.mem_antidiagonal.mpr rfl))

attribute [scoped instance] domain

abbrev E := FractionRing ℂ⟦X⟧
abbrev embed : ℂ⟦X⟧ →+* E := algebraMap _ _
abbrev scalar : ℂ →+* E := embed.comp (C ℂ)
theorem faithful : Injective embed := IsFractionRing.injective _ _
theorem scalar_faithful : Injective scalar := faithful.comp C_injective

def extend (h : ℂ⟦X⟧ →+* ℂ⟦X⟧) (hh : Injective h) : E →+* E :=
  IsFractionRing.lift (g:=embed.comp h) (faithful.comp hh)

theorem extend_val (h : ℂ⟦X⟧ →+* ℂ⟦X⟧) (hh : Injective h) (x : ℂ⟦X⟧) :
    extend h hh (embed x) = embed (h x) :=
  IsFractionRing.lift_algebraMap (g:=embed.comp h) (faithful.comp hh) x

def conjugate (σ : ℂ →+* ℂ) : E →+* E :=
  extend (PowerSeries.map σ) (PowerSeries.map_injective σ σ.injective)

theorem rescale_inj {a : ℂ} (ha : a ≠ 0) : Injective (rescale a) := by
  intro x y e
  apply PowerSeries.ext
  intro n
  have h := congrArg (coeff ℂ n) e
  rw [coeff_rescale,coeff_rescale] at h
  exact mul_left_cancel₀ (pow_ne_zero n ha) h

def spin (a : ℂˣ) : E →+* E := extend (rescale a.val) (rescale_inj a.ne_zero)

theorem conjugate_val (σ : ℂ →+* ℂ) (x : ℂ⟦X⟧) :
    conjugate σ (embed x) = embed (PowerSeries.map σ x) := extend_val _ _ _

theorem spin_val (a : ℂˣ) (x : ℂ⟦X⟧) :
    spin a (embed x) = embed (rescale a.val x) := extend_val _ _ _


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

theorem conjugate_scalar (σ : ℂ →+* ℂ) (a : ℂ) :
    conjugate σ (scalar a) = scalar (σ a) := by
  change conjugate σ (embed (C ℂ a)) = _
  rw [conjugate_val,map_C]
  rfl

theorem conjugate_X (σ : ℂ →+* ℂ) : conjugate σ (embed X) = embed X := by
  rw [conjugate_val,map_X]

theorem spin_scalar (a : ℂˣ) (c : ℂ) : spin a (scalar c) = scalar c := by
  change spin a (embed (C ℂ c)) = embed (C ℂ c)
  rw [spin_val]
  apply congrArg embed
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,coeff_C]
  by_cases e : n = 0
  · subst n;simp
  · rw [if_neg e,mul_zero]

theorem spin_X (a : ℂˣ) : spin a (embed X) = scalar a * embed X := by
  rw [spin_val,rescale_X,map_mul];rfl

theorem spin_mul (a b : ℂˣ) (x : E) : spin (a*b) x = spin a (spin b x) := by
  suffices h : spin (a*b) = (spin a).comp (spin b) from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro s
  change spin (a*b) (embed s) = spin a (spin b (embed s))
  rw [spin_val,spin_val,spin_val,Units.val_mul,rescale_rescale,mul_comm]

theorem spin_one (x : E) : spin 1 x = x := by
  suffices h : spin 1 = RingHom.id E from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro s
  change spin 1 (embed s) = embed s
  rw [spin_val,Units.val_one,rescale_one];rfl

theorem conjugate_spin (σ : ℂ →+* ℂ) (a : ℂˣ) (x : E) :
    conjugate σ (spin a x) = spin (Units.map σ.toMonoidHom a) (conjugate σ x) := by
  suffices h : (conjugate σ).comp (spin a) =
      (spin (Units.map σ.toMonoidHom a)).comp (conjugate σ) from DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro s
  change conjugate σ (spin a (embed s)) = spin _ (conjugate σ (embed s))
  rw [spin_val,conjugate_val,conjugate_val,spin_val]
  apply congrArg embed
  apply PowerSeries.ext
  intro n
  rw [coeff_map,coeff_rescale,coeff_rescale,coeff_map,map_mul,map_pow]
  rfl


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.conjugate_spin
