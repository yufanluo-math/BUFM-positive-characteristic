import KTCentralStar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}


abbrev UnitsAt (g : GL ι K) := (AdjoinRoot g.val.charpoly)ˣ

def unitsAt (g : GL ι K) : UnitsAt g →* GL ι K :=
  Units.map (realize g.val).toMonoidHom

lemma unitsAt_val (a : UnitsAt g) : (unitsAt g a).val = realize g.val a.val := rfl

theorem unitsAt_injective (h : g.val.charpoly.Separable) : Function.Injective (unitsAt g) :=
  Units.map_injective (realize_injective h)

lemma unitsAt_commutes (a : UnitsAt g) : Commute (unitsAt g a) g :=
  Units.ext (realize_commute (x:=a.val)).symm

theorem unitsAt_iff (h : g.val.charpoly.Separable) (x : GL ι K) :
    Commute x g ↔ ∃ a : UnitsAt g, unitsAt g a = x := by
  constructor
  · intro e
    have hh (b : GL ι K) (hb : Commute b g) : ∃ a, realize g.val a = b.val := by
      change b.val ∈ (realize g.val).range
      rw [realize_range h,Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact congrArg Units.val hb.symm.eq
    obtain ⟨a,ha⟩ := hh x e
    obtain ⟨b,hb⟩ := hh x⁻¹ e.inv_left
    have hv : a*b = 1 := by
      apply realize_injective h
      rw [map_mul,ha,hb,map_one,← Units.val_mul,mul_inv_cancel]
      rfl
    exact ⟨⟨a,b,hv,(mul_comm b a).trans hv⟩,Units.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact unitsAt_commutes _

variable (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)

def bar : UnitsAt g →* UnitsAt g :=
  Units.map (involution hσ hg h).toMonoidHom

theorem bar_apply (a : UnitsAt g) :
    unitsAt g (bar hσ hg h a) = dagger σ (unitsAt g a) :=
  Units.ext (involution_apply hg h hσ a.val)

theorem bar_twice : Function.Involutive (bar hσ hg h) :=
  fun a ↦ Units.ext (twice hg h hσ a.val)

def productNorm : UnitsAt g →* UnitsAt g :=
  MonoidHom.id _ * bar hσ hg h

theorem norm_one (a : UnitsAt g) :
    unitsAt g a ∈ subgroup σ ι ↔ productNorm hσ hg h a = 1 := by
  rw [unitary σ _,← bar_apply hσ hg h,← map_inv,(unitsAt_injective h).eq_iff]
  change bar hσ hg h a = a⁻¹ ↔ a * bar hσ hg h a = 1
  rw [mul_eq_one_iff_eq_inv']

theorem invariant_iff (a : UnitsAt g) :
    invariant σ g (unitsAt g a) ↔ bar hσ hg h a = a := by
  rw [invariant,← bar_apply hσ hg h,(unitsAt_injective h).eq_iff,action,(unitary _ _).mp hg,
    (unitsAt_commutes a).symm.eq,mul_inv_cancel_right,and_iff_left rfl]

#print axioms unitsAt_iff
#print axioms norm_one
end BUFM.Jacquet.Transpose.Regular
end
