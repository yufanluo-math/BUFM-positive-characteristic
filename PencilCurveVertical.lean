import PencilCurveJacobi
import Mathlib.RingTheory.Nakayama

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open scoped Pointwise
variable [IsDedekindDomain S]

theorem local_dedekind {I P : Ideal S} (hI : I ≠ ⊥) (hP : P ≠ ⊤) :
    ∃ (x s : S), x ∈ I ∧ x ≠ 0 ∧ s ∉ P ∧ ∀ b ∈ I, x ∣ s*b := by
  have h : ¬ I ≤ I * P := by
    intro e
    have E : I * P = I * 1 := (le_antisymm Ideal.mul_le_right e).trans (mul_one I).symm
    exact hP ((mul_left_cancel₀ (show I ≠ 0 from hI) E).trans Ideal.one_eq_top)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (I:Set S) ⊆ ((I * P : Ideal S):Set S) from h)
  have hn : x ≠ 0 := fun e => hx' (e.symm ▸ Ideal.zero_mem (I*P))
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hx)
  have he : ¬ J ≤ P := fun e => hx' (Ideal.mul_mono_right (I:=I) e (hJ ▸ Ideal.mem_span_singleton_self x))
  obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp (show ¬ (J:Set S) ⊆ (P:Set S) from he)
  refine ⟨x,s,hx,hn,hs',?_⟩
  intro b hb
  rw [←Ideal.mem_span_singleton,hJ,mul_comm s b]
  exact Ideal.mul_mem_mul hb hs


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

def Sat (π : R) (I : Ideal R) := ∀ z, π*z ∈ I → z ∈ I

include hν hπ in
theorem local_mod {I P : Ideal R} (hI : I.map ν ≠ ⊥) (hP : P.IsMaximal)
    (h : π ∈ P) (hS : Sat π I) :
    ∃ x, x ∈ I ∧ ¬π∣x ∧ I ≤ Ideal.span {x} ⊔ P * I := by
  have hK : RingHom.ker ν ≤ P := fun a ha => P.mem_of_dvd ((hπ _).mp (RingHom.mem_ker.mp ha)) h
  have hT : P.map ν ≠ ⊤ := by
    intro e
    apply hP.ne_top
    have he := Ideal.comap_map_of_surjective' ν hν P
    rw [e,sup_eq_left.mpr hK,Ideal.comap_top] at he
    exact he.symm
  obtain ⟨x',s',hx',hn,hs',he⟩ := local_dedekind hI hT
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective ν hν).mp hx'
  obtain ⟨s,rfl⟩ := hν s'
  obtain ⟨c,t,ht,he'⟩ := hP.exists_inv (show s ∉ P from fun hs => hs' (Ideal.mem_map_of_mem ν hs))
  refine ⟨x,hx,mt (hπ _).mpr hn,?_⟩
  intro b hb
  obtain ⟨z,hz⟩ := he (ν b) (Ideal.mem_map_of_mem ν hb)
  obtain ⟨u,rfl⟩ := hν z
  have hu : ν (s*b-x*u)=0 := by rw [map_sub,map_mul,map_mul,hz,sub_self]
  obtain ⟨w,hw⟩ := (hπ _).mp hu
  have hw' := hS w (by rw [←hw]; exact I.sub_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ hx))
  have hw'' : π*w ∈ P*I := Ideal.mul_mem_mul h hw'
  exact Submodule.mem_sup.mpr ⟨c*(x*u),(Ideal.span _).mul_mem_left _
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)),c*(π*w)+t*b,
    (P*I).add_mem ((P*I).mul_mem_left _ hw'') (Ideal.mul_mem_mul ht hb),by
      rw [←add_assoc,←mul_add,←hw,add_sub_cancel,←mul_assoc,←add_mul,he',one_mul]⟩


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

theorem sat_span (hp : Prime π) {a : R} (ha : ¬π ∣ a) : Sat π (Ideal.span {a}) := by
  intro z hz
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hz
  have he : π ∣ a*t := ht ▸ dvd_mul_right π z
  obtain ⟨x,hx⟩ := (hp.dvd_mul.mp he).resolve_left ha
  rw [hx,mul_left_comm] at ht
  exact Ideal.mem_span_singleton.mpr ⟨x,mul_left_cancel₀ hp.ne_zero ht⟩

theorem sat_power (hp : Prime π) {I : Ideal R} (n : ℕ)
    (h : ∀ P : Ideal R, P.IsMaximal → π ∈ P →
       ∃ x, x ∈ I ∧ ¬π∣x ∧ I ≤ Ideal.span {x} ⊔ P * I) : Sat π (I^n) := by
  intro z hz
  by_contra hn
  let C := (I^n : Ideal R).colon (Submodule.span R {z})
  have hC : C ≠ ⊤ := by
    intro e
    have h₁ := Submodule.mem_colon_singleton.mp ((Ideal.eq_top_iff_one C).mp e)
    rw [one_smul] at h₁
    exact hn h₁
  obtain ⟨P,hP,hCP⟩ := C.exists_le_maximal hC
  have hπ : π ∈ P := hCP (Submodule.mem_colon_singleton.mpr hz)
  obtain ⟨x,hx,hx',e⟩ := h P hP hπ
  obtain ⟨s,hs,he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I:=P) (IsNoetherian.noetherian I) le_rfl e
  have hs' : s ∉ P := by
    intro h
    have h₁ := P.sub_mem h hs
    rw [sub_sub_cancel] at h₁
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h₁)
  have h₁ : Ideal.span {s} * I ≤ Ideal.span {x} :=
    Ideal.span_singleton_mul_le_iff.mpr fun b hb => he (Submodule.smul_mem_pointwise_smul b s I hb)
  have h₂ := pow_le_pow_left' h₁ n
  rw [mul_pow,Ideal.span_singleton_pow,Ideal.span_singleton_pow] at h₂
  have h₃ := Ideal.span_singleton_mul_le_iff.mp h₂ _ hz
  rw [mul_left_comm] at h₃
  have h₄ := sat_span hp (mt hp.dvd_of_dvd_pow hx') _ h₃
  have h₅ : Ideal.span {x^n} ≤ I^n := (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hx n)
  exact hs' (hP.isPrime.mem_of_pow_mem n (hCP (Submodule.mem_colon_singleton.mpr (h₅ h₄))))


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)
variable {D : Type w} [CommRing D] [Algebra R D] [IsLocalization.Away π D]

theorem Sat.cancel {I : Ideal R} (h : Sat π I) (m : ℕ) {a : R} (h' : π^m*a ∈ I) : a ∈ I := by
  induction m with
  | zero => simpa using h'
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h'
    exact ih (h _ h')

theorem sat_comap (π : R) [IsLocalization.Away π D] (J : Ideal D) :
    Sat π (J.comap (algebraMap R D)) := by
  intro z hz
  change algebraMap R D (π*z) ∈ J at hz
  rw [map_mul] at hz
  obtain ⟨x,hx⟩ := (IsLocalization.Away.algebraMap_isUnit (S:=D) π).exists_left_inv
  have h := J.mul_mem_left x hz
  rw [←mul_assoc,hx,one_mul] at h
  exact h

theorem Sat.contraction (D : Type*) [CommRing D] [Algebra R D] [IsLocalization.Away π D]
    (hp : π ≠ 0) {I : Ideal R} (h : Sat π I) :
    (I.map (algebraMap R D)).comap (algebraMap R D) = I := by
  have hi : Injective (algebraMap R D) := IsLocalization.injective D
    (show Submonoid.powers π ≤ R⁰ from fun x hx => by
      obtain ⟨i,rfl⟩ := hx
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hp))
  refine le_antisymm ?_ Ideal.le_comap_map
  intro a ha
  obtain ⟨⟨⟨z,hz⟩,⟨_,⟨i,rfl⟩⟩⟩,he⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers π) D
      (I:=I) (z:=algebraMap R D a)).mp ha
  have h₁ : a * π ^ i = z := hi ((map_mul _ _ _).trans he)
  exact h.cancel i (by rw [mul_comm,h₁]; exact hz)


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)
variable {D : Type w} [CommRing D] [Algebra R D] [IsLocalization.Away π D]

include hν hπ in
theorem power_extend (hp : Prime π) (hn : n ≠ 0) {a : R} (ha : ν a ≠ 0)
    (h : Power n (algebraMap R D a)) : Power n a := by
  obtain ⟨J,hJ⟩ := h
  let I := J.comap (algebraMap R D)
  have hs : Sat π I := sat_comap π J
  have ht := sat_span hp (mt (hπ a).mpr ha)
  have hf : a ∈ I := by
    apply (show J^n ≤ J from Ideal.pow_le_self hn)
    rw [hJ]
    exact Ideal.mem_span_singleton_self _
  have hI : I.map ν ≠ ⊥ := fun e =>
    ha ((Ideal.mem_bot.mp (e ▸ Ideal.mem_map_of_mem ν hf)))
  have hu := sat_power hp n (fun _ hp hm => local_mod ν hν hπ hI hp hm hs)
  refine ⟨I,?_⟩
  have h₁ : (I^n).map (algebraMap R D) = (Ideal.span {a}).map (algebraMap R D) := by
    rw [Ideal.map_pow,show I.map (algebraMap R D) = J from
      IsLocalization.map_comap (Submonoid.powers π) D J,hJ,Ideal.map_span,Set.image_singleton]
  exact (hu.contraction D hp.ne_zero).symm.trans ((congrArg (Ideal.comap (algebraMap R D)) h₁).trans
    (ht.contraction D hp.ne_zero))


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.power_extend
