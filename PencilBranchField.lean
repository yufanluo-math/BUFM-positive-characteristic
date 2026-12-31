import PencilBranchCharts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic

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

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

theorem extend_closed {F : Type w} [Field F] [IsAlgClosed F]
    [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
    (σ : R →+* F) (hσ : Injective σ) :
    ∃ φ : Ω →+* F, ∀ r, φ (algebraMap R Ω r) = σ r := by
  letI := σ.toAlgebra
  haveI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr hσ
  letI : NoZeroSMulDivisors R F := inferInstance
  letI : NoZeroSMulDivisors R Ω := inferInstance
  let φ : Ω →ₐ[R] F := IsAlgClosed.lift
  exact ⟨φ.toRingHom,φ.commutes⟩

theorem extend_self [IsAlgClosed Ω] {K : Type u} [Field K]
    (β : K →+* Ω) (g : K →+* K) : ∃ τ : Ω →+* Ω, ∀ x, τ (β x) = β (g x) := by
  letI := β.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K Ω
  let V := Algebra.adjoin K (Set.range (fun x : s => x.val))
  let i := algebraMap V Ω
  let e : MvPolynomial s K ≃ₐ[K] V := hs.1.aevalEquiv
  let h := i.comp (e.toRingEquiv.toRingHom.comp
    ((MvPolynomial.map g).comp e.symm.toRingEquiv.toRingHom))
  have hi : Injective i := Subtype.val_injective
  haveI : FaithfulSMul V Ω := (faithfulSMul_iff_algebraMap_injective V Ω).mpr hi
  haveI : Algebra.IsAlgebraic V Ω := hs.isAlgebraic
  have hh : Injective h := hi.comp (e.injective.comp
    ((MvPolynomial.map_injective g g.injective).comp e.symm.injective))
  obtain ⟨τ,hτ⟩ := extend_closed (Ω:=Ω) h hh
  refine ⟨τ,fun x => ?_⟩
  change τ (i (algebraMap K V x)) = i (algebraMap K V (g x))
  rw [show i = algebraMap V Ω from rfl,hτ]
  change i (e (MvPolynomial.map g (e.symm (algebraMap K V x)))) = _
  rw [e.symm.commutes,MvPolynomial.algebraMap_eq,MvPolynomial.map_C,
    ←MvPolynomial.algebraMap_eq,e.commutes]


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

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

variable {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A]
    [Algebra R Ω] [IsAlgClosed Ω]

theorem lift_char {M : Type w} [Field M] (i : Ω →+* M) (f : A →+* M)
    (hc : ∀ r, i (algebraMap R Ω r) = f (algebraMap R A r)) :
    ∃ b : A →ₐ[R] Ω, ∀ a, i (b a) = f a := by
  letI := i.toAlgebra
  have he (a : A) : ∃ x : Ω, i x = f a := by
    have hi : IsIntegral Ω (f a) := IsIntegral.map_of_comp_eq (algebraMap R Ω) f
      (RingHom.ext hc) (Algebra.IsIntegral.isIntegral a)
    obtain ⟨x,hx⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k:=Ω) (K:=integralClosure Ω M) |>.2 (⟨f a,hi⟩ : integralClosure Ω M)
    exact ⟨x,congrArg Subtype.val hx⟩
  choose b hb using he
  let q : A →ₐ[R] Ω := {
    toFun := b
    map_zero' := i.injective (by rw [hb,map_zero,map_zero])
    map_one' := i.injective (by rw [hb,map_one,map_one])
    map_add' := fun a c => i.injective (by rw [hb,map_add,map_add,hb,hb])
    map_mul' := fun a c => i.injective (by rw [hb,map_mul,map_mul,hb,hb])
    commutes' := fun r => i.injective ((hb _).trans (hc r).symm) }
  exact ⟨q,hb⟩

theorem exhaustive {S : Type w} [Finite S] [Algebra.IsAlgebraic R Ω] [FaithfulSMul R Ω]
    (e : S ≃ (A →ₐ[R] Ω)) (ρ : R →+* E) (hρ : Injective ρ)
    (b : S → A →+* E) (hb : Injective b) (h : ∀ x r, b x (algebraMap R A r) = ρ r)
    (g : A →+* E) (hg : ∀ r, g (algebraMap R A r) = ρ r) :
    ∃! x, b x = g := by
  let j := algebraMap E (AlgebraicClosure E)
  obtain ⟨i,hi⟩ := extend_closed (Ω:=Ω) (j.comp ρ) (j.injective.comp hρ)
  have lift (q : A →+* E) (hq : ∀ r, q (algebraMap R A r) = ρ r) :
      ∃ y : A →ₐ[R] Ω, ∀ a, i (y a) = j (q a) := by
    refine lift_char i (j.comp q) (fun r => ?_)
    rw [hi,RingHom.comp_apply,RingHom.comp_apply,hq]
  choose d hd using fun x => lift (b x) (h x)
  have hi' : Injective (e.symm ∘ d) := by
    intro x y hxy
    have hx : d x = d y := e.symm.injective hxy
    apply hb
    ext a
    apply j.injective
    rw [←hd,←hd,hx]
  obtain ⟨q,hq⟩ := lift g hg
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi' (e.symm q)
  have he : d x = q := e.symm.injective hx
  have hxg : b x = g := by
    ext a
    apply j.injective
    rw [←hd,he,hq]
  exact ⟨x,hxg,fun y hy => hb (hy.trans hxg.symm)⟩


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.exhaustive
#print axioms BUFM.PoleProof.Branch.extend_self
