import CoreBatch10149
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.NumberTheory.RamificationInertia.Galois


-- PencilTaylorRamification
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]

theorem vertical_dvr [IsDedekindDomain B] [IsNoetherianRing R]
    {e : B[X] →+* R} (he : Injective e) (hf : Fractional e)
    {v : Ideal B} [v.IsMaximal] (hv : v ≠ ⊥) (P : Ideal R) [P.IsPrime]
    (h : ∀ p, e p ∈ P ↔ p.map (Ideal.Quotient.mk v) = 0) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let S := Localization.AtPrime P
  let j := algebraMap R S
  let g := j.comp e
  have hi : Injective g := (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors).comp he
  have hg : Fractional g := (Fractional.localization P.primeCompl).comp hf
  have hm (p : B[X]) : g p ∈ maximalIdeal S ↔ p.map (Ideal.Quotient.mk v) = 0 :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P _).trans (h _)
  have hc : v = (maximalIdeal S).comap (g.comp C) := by
    ext b
    change b ∈ v ↔ g (C b) ∈ maximalIdeal S
    rw [hm,map_C,map_eq_zero_iff _ C_injective,Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨a,ha,ha',hd,-⟩ := constant_power_parameter (f:=g.comp C) (hi.comp C_injective) v hv hc
  have ht : g (C a) ∈ maximalIdeal S := show a ∈ (maximalIdeal S).comap (g.comp C)
    from hc ▸ ha'
  obtain ⟨-,hdiv⟩ := hg.vertical_prime hi v ha ha' ht hd
  have hh : maximalIdeal S = Ideal.span {g (C a)} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ht)
    intro x hx
    obtain ⟨b,c,u,w⟩ := hg x
    rw [Ideal.mem_span_singleton,←u.dvd_mul_right,w,hdiv,←hm,←w]
    exact Ideal.mul_mem_right _ _ hx
  have hP : P ≠ ⊥ := P.ne_bot_iff.mpr ⟨e (C a), (h _).mpr ((hm _).mp ht),
    fun h' => ha ((congrArg j h').trans (map_zero _))⟩
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have ht' : IsDiscreteValuationRing S ↔ (maximalIdeal S).IsPrincipal :=
    (IsDiscreteValuationRing.TFAE S (IsLocalization.AtPrime.not_isField R hP S)).out 0 4
  exact ht'.mpr ⟨_,hh⟩

theorem dvr_minimal (P : Ideal R) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)]
    {Q : Ideal R} [hQ : Q.IsPrime] (h : Q < P) : Q = ⊥ := by
  let S := Localization.AtPrime P
  let i := algebraMap R S
  have hd : Disjoint (P.primeCompl : Set R) (Q : Set R) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (h.le hy)
  have hq := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl S Q hQ hd
  have hc : (Q.map i).comap i = Q :=
    IsLocalization.comap_map_of_isPrime_disjoint P.primeCompl S Q hQ hd
  by_contra hn
  have hn' : Q.map i ≠ ⊥ := by
    obtain ⟨b,hb,hb'⟩ := Q.ne_bot_iff.mp hn
    exact (Q.map i).ne_bot_iff.mpr ⟨_,Ideal.mem_map_of_mem i hb,
      (map_ne_zero_iff _ (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr hb'⟩
  have hh := IsLocalRing.eq_maximalIdeal (hq.isMaximal hn')
  rw [hh] at hc
  have he : (maximalIdeal S).comap i = P := IsLocalization.AtPrime.comap_maximalIdeal S P
  rw [he] at hc
  exact h.ne hc.symm

theorem vertical_above [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra R A] [Algebra.IsIntegral R A] (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥)
    [IsDiscreteValuationRing (Localization.AtPrime (P.comap (algebraMap R A)))] :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let S := Localization.AtPrime P
  let i := algebraMap A S
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hF : ¬IsField S := IsLocalization.AtPrime.not_isField _ hp S
  have ht : IsDiscreteValuationRing S ↔ IsIntegrallyClosed S ∧ ∃! Q : Ideal S, Q ≠ ⊥ ∧ Q.IsPrime :=
    (IsDiscreteValuationRing.TFAE S hF).out 0 3
  refine ht.mpr
    ⟨isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors,
      maximalIdeal S,⟨?_,inferInstance⟩,?_⟩
  · intro h
    have h' : P.map i = maximalIdeal S := Localization.AtPrime.map_eq_maximalIdeal
    have h'' : (maximalIdeal S).comap i = P := IsLocalization.AtPrime.comap_maximalIdeal S P
    obtain ⟨a,ha,ha'⟩ := P.ne_bot_iff.mp hp
    have hz := Ideal.mem_map_of_mem i ha
    rw [h',h] at hz
    exact (map_ne_zero_iff _ (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr ha' hz
  rintro Q ⟨hn,hQ⟩
  let q := Q.comap i
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : q.map i = Q := IsLocalization.map_comap P.primeCompl _ Q
  have nq : q ≠ ⊥ := fun h => hn (by rw [←hq,h,Ideal.map_bot])
  have hle : q ≤ P := by
    intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mp
      (IsLocalRing.le_maximalIdeal hQ.ne_top hx)
  suffices q = P by rw [←hq,this]; exact Localization.AtPrime.map_eq_maximalIdeal
  apply le_antisymm hle
  intro x hx
  by_contra h
  have hl := Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hx,h⟩
    (Algebra.IsIntegral.isIntegral (R:=R) x)
  exact nq (Ideal.eq_bot_of_comap_eq_bot (dvr_minimal _ hl))

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]

theorem perturb_unit {a b : O} (ha : IsUnit a) (hb : b ∈ maximalIdeal O) :
    IsUnit (a + b) := by
  by_contra h
  have hh := (maximalIdeal O).sub_mem (show a+b ∈ maximalIdeal O from h) hb
  rw [add_sub_cancel_right] at hh
  exact hh ha

theorem simple_change (P : R[X]) (e : R →+* O) {x y : O}
    (hy : x-y ∈ maximalIdeal O) (hp : IsUnit ((derivative P).eval₂ e y)) (z : O) :
    z ∣ P.eval₂ e x - P.eval₂ e y ↔ z ∣ x-y := by
  obtain ⟨b,h⟩ := binomExpansion (P.map e) y (x-y)
  rw [add_sub_cancel,derivative_map,eval_map,eval_map,eval_map] at h
  rw [h,show P.eval₂ e y + (derivative P).eval₂ e y * (x-y) + b * (x-y)^2 -
    P.eval₂ e y = ((derivative P).eval₂ e y + b * (x-y)) * (x-y) by ring]
  exact (perturb_unit hp (Ideal.mul_mem_left _ b hy)).dvd_mul_left

theorem close_on_prime {x s b : A} {c : O} (hc : Irreducible c)
    (f g : A →+* O)
    (hx : g x ∈ maximalIdeal O) (hs : IsUnit (f s))
    (hf : f s * f x = c * f b) (hg : g s * g x = c * g b)
    {n : ℕ} (h : ∀ a, c^n ∣ f a - g a) :
    c^(n+1) ∣ f x - g x := by
  apply hs.dvd_mul_left.mp
  rw [show f s * (f x - g x) = c * (f b-g b) - g x * (f s-g s) by
    rw [mul_sub,hf,mul_sub,← hg]; ring]
  rw [pow_succ']
  rw [hc.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
  exact dvd_sub (mul_dvd_mul dvd_rfl (h _)) (mul_dvd_mul hx (h _))

theorem agree_of_taylor {c : O} (hc : Irreducible c)
    (e : R →+* A) (f g : A →+* O) (hef : f.comp e = g.comp e)
    (h₀ : ∀ a, f a - g a ∈ maximalIdeal O)
    (h₁ : ∀ a, ∃ P : R[X], g (P.eval₂ e a) ∈ maximalIdeal O ∧
      IsUnit (g ((derivative P).eval₂ e a)))
    (h₂ : ∀ x, g x ∈ maximalIdeal O → ∃ s b, IsUnit (g s) ∧
      f s * f x = c * f b ∧ g s * g x = c * g b) :
    f = g := by
  have hd (n : ℕ) (a : A) : c^n ∣ f a - g a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨P,hx,hp⟩ := h₁ a
      obtain ⟨s,b,hs,hf,hg⟩ := h₂ _ hx
      have hs' : IsUnit (f s) := by
        simpa using perturb_unit hs (h₀ s)
      have ht := close_on_prime hc f g hx hs' hf hg ih
      rw [hom_eval₂,hom_eval₂,hef] at ht
      rw [hom_eval₂] at hp
      exact (simple_change P (g.comp e) (h₀ a) hp _).mp ht
  refine RingHom.ext (fun a => sub_eq_zero.mp ?_)
  by_contra h
  obtain ⟨n,hn⟩ := FiniteMultiplicity.of_not_isUnit hc.not_isUnit h
  exact hn (hd (n+1) a)

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]

theorem clear_prime [IsDomain A] (g : A →+* O)
    (P : Ideal A) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (hP : ∀ a, a ∈ P ↔ g a ∈ maximalIdeal O)
    (c : A) (hc : Irreducible (g c)) {x : A} (hx : g x ∈ maximalIdeal O) :
    ∃ s b, IsUnit (g s) ∧ s * x = c * b := by
  let S := Localization.AtPrime P
  let j := algebraMap A S
  have hu (y : P.primeCompl) : IsUnit (g y) := by
    by_contra h
    exact y.2 ((hP y).mpr h)
  let G : S →+* O := IsLocalization.lift hu
  have hG (a : A) : G (j a) = g a := IsLocalization.lift_eq hu _
  haveI : IsLocalHom G := by
    constructor
    intro a ha
    obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj P.primeCompl a
    change a*j s = j b at he
    have hg : IsUnit (g b) := by rw [←hG,←he,map_mul,hG]; exact ha.mul (hu s)
    have h : IsUnit (j b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff S P b).mpr (fun h' => (hP b).mp h' hg)
    rw [←he,IsUnit.mul_iff] at h
    exact h.1
  have hir : Irreducible (j c) := Irreducible.of_map (f := G) (by rwa [hG])
  have ht : j x ∈ maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr ((hP x).mpr hx)
  rw [hir.maximalIdeal_eq, Ideal.mem_span_singleton] at ht
  obtain ⟨a,ha⟩ := ht
  obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj P.primeCompl a
  change a*j s = j b at he
  refine ⟨s,b,hu s,?_⟩
  apply (show Injective j from IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)
  rw [mul_comm,map_mul,ha,mul_assoc,he,map_mul]

theorem agree_via_local [IsDomain A] (e : R →+* A) (f g : A →+* O)
    (hef : f.comp e = g.comp e)
    (P : Ideal A) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (hP : ∀ a, a ∈ P ↔ g a ∈ maximalIdeal O)
    (c : R) (hc : Irreducible (g (e c)))
    (h₀ : ∀ a, f a - g a ∈ maximalIdeal O)
    (h₁ : ∀ a, ∃ Q : R[X], g (Q.eval₂ e a) ∈ maximalIdeal O ∧
      IsUnit (g ((derivative Q).eval₂ e a))) :
    f = g := by
  apply agree_of_taylor hc e f g hef h₀ h₁
  intro x hx
  obtain ⟨s,b,hs,he⟩ := clear_prime g P hP (e c) hc hx
  have hh : f (e c) = g (e c) := RingHom.congr_fun hef _
  exact ⟨s,b,hs,by rw [←map_mul,he,map_mul,hh],by rw [←map_mul,he,map_mul]⟩

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]

variable {S : Type u} [CommRing S] [Algebra S R] [Algebra R A]

abbrev base : S →+* A := (algebraMap R A).comp (algebraMap S R)

theorem algebraic_reduction (M : Submonoid S) [IsLocalization M R]
    {B : Type u} [CommRing B] (g : A →+* F) (h : B →+* F) (j : S →+* B)
    (e : g.comp (base (S:=S) (R:=R)) = h.comp j)
    {x : A} (hx : IsIntegral R x) :
    ∃ P : B[X], P ≠ 0 ∧ P.eval₂ h (g x) = 0 := by
  obtain ⟨q,hq,hy⟩ := hx
  change q.eval₂ (algebraMap R A) x = 0 at hy
  have hy' := congrArg g hy
  rw [hom_eval₂,map_zero] at hy'
  let P := IsLocalization.integerNormalization M q
  have hh : P.eval₂ (g.comp (base (S:=S) (R:=R))) (g x) = 0 :=
    IsLocalization.integerNormalization_eval₂_eq_zero M (g.comp (algebraMap R A)) q hy'
  rw [e] at hh
  refine ⟨P.map j,?_,by rw [eval₂_map]; exact hh⟩
  intro hp
  obtain ⟨b,hb⟩ := IsLocalization.integerNormalization_spec M q
  have hb' : algebraMap S R (P.coeff q.natDegree) = algebraMap S R b := by
    rw [show P = _ from rfl,hb,hq.coeff_natDegree,Algebra.smul_def,mul_one]
  have ht : j (P.coeff q.natDegree) = 0 := by rw [←coeff_map,hp,coeff_zero]
  have hu := ((IsLocalization.map_units R b).map (g.comp (algebraMap R A))).ne_zero
  apply hu
  rw [←hb']
  exact (RingHom.congr_fun e (P.coeff q.natDegree)).trans (by rw [RingHom.comp_apply,ht,map_zero])

theorem simple_lift [Finite k] (M : Submonoid S) [IsLocalization M R]
    (g : A →+* FractionSeries F) (h : k →+* F) (j : S →+* k[X]) (hj : Surjective j)
    (e : g.comp (base (S:=S) (R:=R)) = (powerMap h).comp j) {x : A} (hx : IsIntegral R x) :
    ∃ Q : S[X], g (Q.eval₂ (base (R:=R)) x) = 0 ∧
      g ((derivative Q).eval₂ (base (R:=R)) x) ≠ 0 := by
  obtain ⟨P,hP,hd⟩ := power_simple h (algebraic_reduction M g (powerMap h) j e hx)
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective j hj P
  rw [eval₂_map] at hP
  rw [derivative_map,eval₂_map] at hd
  refine ⟨Q,?_,?_⟩ <;> rw [hom_eval₂,e] <;> assumption

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]

variable {B : Type u} [CommRing B] [Algebra B[X] R] [Algebra R A] [Algebra.IsIntegral R A]

def agreesAt (R : Type u) [CommRing R] [Algebra B[X] R] [Algebra R A]
    (e : B →+* O) (g : A →+* Gauss O) : Prop :=
  ∀ f : B[X], g (base (R:=R) f) = into O (f.map e)

theorem agreesAt.residue (e : B →+* O) (g : A →+* Gauss O) (h : agreesAt R e g)
    (d : B →+* k) (j : k →+* ResidueField O) (hd : ∀ x, residue O (e x) = j (d x)) :
    ((gaussMap O).comp g).comp (base (S:=B[X]) (R:=R)) =
      (powerMap j).comp (mapRingHom d) := by
  apply RingHom.ext
  intro f
  change gaussMap O (g (base (R:=R) f)) = powerMap j (f.map d)
  rw [h f,gaussMap_poly e d j hd]

theorem unique_branch [IsDomain A] [Finite k] (M : Submonoid B[X]) [IsLocalization M R]
    (e : B →+* O) (f g : A →+* Gauss O) (hf : agreesAt R e f) (hg : agreesAt R e g)
    (d : B →+* k) (hs : Surjective d) (j : k →+* ResidueField O) (hd : ∀ x, residue O (e x) = j (d x))
    (c : B) (hc : Irreducible (e c))
    (P : Ideal A) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)]
    (hP : ∀ a, a ∈ P ↔ gaussMap O (g a) = 0)
    (h₀ : ∀ a, gaussMap O (f a) = gaussMap O (g a)) :
    f = g := by
  haveI := gauss_dvr O
  have hfg : f.comp (base (S:=B[X]) (R:=R)) = g.comp (base (S:=B[X]) (R:=R)) :=
    RingHom.ext (fun a => (hf a).trans (hg a).symm)
  have hu : Irreducible (g (base (R:=R) (C c))) := by
    rw [hg,map_C,coe_C]
    exact into_irred hc
  refine agree_via_local _ f g hfg P (fun a => (hP a).trans (gaussMap_zero _)) (C c) hu ?_ ?_
  · intro a
    rw [←gaussMap_zero,map_sub,h₀,sub_self]
  intro a
  obtain ⟨Q,hx,hv⟩ := simple_lift M ((gaussMap O).comp g) j (mapRingHom d)
    (Polynomial.map_surjective d hs) (hg.residue e g d j hd)
    (Algebra.IsIntegral.isIntegral (R:=R) a)
  refine ⟨Q,(gaussMap_zero _).mp hx,?_⟩
  exact Classical.byContradiction fun h' => hv ((gaussMap_zero _).mpr h')

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]

variable [IsDedekindDomain B] [IsNoetherianRing R] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra B[X] R] [Algebra R A] [Algebra.IsIntegral R A]
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev reductionIdeal (g : A →+* Gauss O) := RingHom.ker ((gaussMap O).comp g)

theorem branch_prime {e : B →+* O} {g : A →+* Gauss O} (hg : agreesAt R e g)
    {v : Ideal B} [v.IsMaximal] {j : B ⧸ v →+* ResidueField O}
    (hd : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)) (f : B[X]) :
    base (R:=R) f ∈ reductionIdeal g ↔ f.map (Ideal.Quotient.mk v) = 0 := by
  letI := Ideal.Quotient.field v
  change ((gaussMap O).comp g).comp (base (R:=R)) f = 0 ↔ _
  rw [hg.residue _ _ (Ideal.Quotient.mk v) j hd]
  exact (map_eq_zero_iff _ (powerMap_injective j) (x := f.map (Ideal.Quotient.mk v)))

theorem arithmetic_branch (M : Submonoid B[X]) [IsLocalization M R]
    (hi : Injective (algebraMap B[X] R))
    {e : B →+* O} (f g : A →+* Gauss O) (hf : agreesAt R e f) (hg : agreesAt R e g)
    {v : Ideal B} [v.IsMaximal] [Finite (B ⧸ v)] {j : B ⧸ v →+* ResidueField O}
    (hd : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)) (c : B) (hc : Irreducible (e c))
    (h₀ : ∀ a, gaussMap O (f a) = gaussMap O (g a)) :
    f = g := by
  letI := Ideal.Quotient.field v
  let P := reductionIdeal g
  haveI : P.IsPrime := RingHom.ker_isPrime ((gaussMap O).comp g)
  have hu : Irreducible (g (base (R:=R) (C c))) := by
    rw [hg,map_C,coe_C]
    exact into_irred hc
  have hcp : base (R:=R) (A:=A) (C c) ∈ P := (gaussMap_zero _).mpr hu.not_isUnit
  have hP : P ≠ ⊥ := P.ne_bot_iff.mpr ⟨_,hcp,fun h => hu.ne_zero (by rw [h,map_zero])⟩
  have hv : v ≠ ⊥ := v.ne_bot_iff.mpr ⟨c,by
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      apply j.injective
      rw [←hd,map_zero,residue_eq_zero_iff]
      exact hc.not_isUnit, fun h => hc.ne_zero (by rw [h,map_zero])⟩
  haveI := vertical_dvr hi (Fractional.localization M) hv (P.comap (algebraMap R A))
    (branch_prime hg hd)
  haveI := vertical_above (R:=R) P hP
  exact unique_branch M e f g hf hg (Ideal.Quotient.mk v) Ideal.Quotient.mk_surjective j hd c hc P
    (fun _ => Iff.rfl) h₀

end Purity.Taylor
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Taylor.arithmetic_branch

end


-- PencilTaylorField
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem agreesAt.composite {e : B →+* O} {g : A →+* Gauss O} (h : agreesAt R e g)
    (u : A ≃ₐ[R] A) : agreesAt R e (g.comp u.toAlgHom.toRingHom) := by
  intro f
  change g (u (algebraMap R A (algebraMap B[X] R f))) = _
  rw [u.commutes]
  exact h f

variable [Algebra A L] [IsFractionRing A L] [IsScalarTower R A L]
    [Module.Finite R A] [IsIntegrallyClosed A]

include K L in
theorem no_branch_inertia (M : Submonoid B[X]) [IsLocalization M R]
    (hi : Injective (algebraMap B[X] R))
    {e : B →+* O} {g : A →+* Gauss O} (hg : agreesAt R e g) (hginj : Injective g)
    {v : Ideal B} [v.IsMaximal] [Finite (B ⧸ v)] {j : B ⧸ v →+* ResidueField O}
    (hd : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)) (c : B) (hc : Irreducible (e c))
    (Q : Ideal A) [hQ : Q.IsPrime]
    (hv : ∀ q : B[X], base (R:=R) q ∈ Q ↔ q.map (Ideal.Quotient.mk v) = 0)
    (u : A ≃ₐ[R] A) (hu : ∀ a, u a - a ∈ Q) (x : A) :
    u x = x := by
  haveI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  let P := reductionIdeal g
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hQP : Q.under R = P.under R := by
    rw [← IsLocalization.map_comap M R (Q.under R),← IsLocalization.map_comap M R (P.under R)]
    congr 1
    ext t
    exact (hv t).trans (branch_prime hg hd t).symm
  haveI : P.LiesOver (Q.under R) := ⟨hQP⟩
  haveI : Q.LiesOver (Q.under R) := ⟨rfl⟩
  obtain ⟨σ,hσ⟩ := Ideal.exists_map_eq_of_isGalois (Q.under R) Q P K L
  have h := arithmetic_branch M hi _ _ (hg.composite (u.trans σ)) (hg.composite σ) hd c hc
    (fun a => by
      have hh := Ideal.mem_map_of_mem σ (hu a)
      rw [hσ,map_sub] at hh
      exact sub_eq_zero.mp ((map_sub ((gaussMap O).comp g) _ _).symm.trans hh))
  exact σ.injective (hginj (RingHom.congr_fun h x))

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
variable [Algebra K E] [Algebra L E] [Algebra R E] [IsScalarTower K L E]
    [IsScalarTower R K E] [IsScalarTower R L E]

theorem generic_inertia (M : Submonoid B[X]) [IsLocalization M R]
    (hi : Injective (algebraMap B[X] R))
    {e : B →+* O} {g : integralClosure R L →+* Gauss O} (hg : agreesAt R e g) (hginj : Injective g)
    {v : Ideal B} [v.IsMaximal] [Finite (B ⧸ v)] {j : B ⧸ v →+* ResidueField O}
    (hd : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)) (c : B) (hc : Irreducible (e c))
    (Q : Ideal (integralClosure R E)) [Q.IsPrime]
    (hv : ∀ q : B[X], base (R:=R) q ∈ Q ↔ q.map (Ideal.Quotient.mk v) = 0)
    (u : E ≃ₐ[K] E) (hu : Inertia Q u) (x : L) :
    u (algebraMap L E x) = algebraMap L E x := by
  let A := integralClosure R L
  haveI := normalization_fraction (R:=R) (K:=K) (L:=L) (A:=A)
  haveI := IsIntegralClosure.finite R K L A
  haveI : IsIntegrallyClosed A := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let U := u.restrictNormal L
  let V := galRestrict R K L A U
  let ι := integralEmbedding R (IsScalarTower.toAlgHom K L E)
  let P := Q.comap ι
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hj : ∀ q : B[X], base (R:=R) q ∈ P ↔ q.map (Ideal.Quotient.mk v) = 0 := by
    intro q
    change ι (base (R:=R) q) ∈ Q ↔ _
    have hq : ι (base (R:=R) q) = base (R:=R) (A:=integralClosure R E) q :=
      Subtype.ext (IsScalarTower.algebraMap_apply R L E (algebraMap B[X] R q)).symm
    rw [hq,hv]
  have hu' : ∀ a, V a - a ∈ P := by
    intro a
    change ι (V a - a) ∈ Q
    have h : ι (V a) = integralEmbedding R u.toAlgHom (ι a) := by
      apply Subtype.ext
      exact (congrArg (algebraMap L E) (algebraMap_galRestrict_apply R U a)).trans
        (u.restrictNormal_commutes L (algebraMap A L a))
    rw [map_sub,h]
    exact hu _
  have hV := no_branch_inertia (K:=K) (L:=L) M hi hg hginj hd c hc P hj V hu'
  have hU : U = 1 := (galRestrict R K L A).injective (by
    rw [map_one]; exact AlgEquiv.ext hV)
  rw [← u.restrictNormal_commutes L x,show u.restrictNormal L = 1 from hU]
  rfl

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem integral_lift [IsIntegrallyClosed O]
    (s : R →+* O) (u : L →+* FractionRing O)
    (hu : ∀ a, u (algebraMap R L a) = algebraMap O _ (s a)) :
    ∃ g : integralClosure R L →+* O, Injective g ∧
      ∀ a, g (algebraMap R _ a) = s a := by
  let i := algebraMap O (FractionRing O)
  let h : integralClosure R L →+* FractionRing O := u.comp (algebraMap _ _)
  have hh (a : integralClosure R L) : IsIntegral O (h a) := by
    obtain ⟨P,hP,ha⟩ := a.2
    change P.eval₂ (algebraMap R L) (a:L) = 0 at ha
    refine ⟨P.map s,hP.map _,?_⟩
    change (P.map s).eval₂ i (u a) = 0
    rw [eval₂_map,show i.comp s = u.comp (algebraMap R L) from
      RingHom.ext fun r => (hu r).symm, ← hom_eval₂,ha,map_zero]
  choose f hf using fun a => IsIntegrallyClosed.algebraMap_eq_of_integral (hh a)
  have hi : Injective i := IsFractionRing.injective _ _
  let g : integralClosure R L →+* O :=
    { toFun := f
      map_zero' := hi (by rw [hf,map_zero,map_zero])
      map_one' := hi (by rw [hf,map_one,map_one])
      map_add' x y := hi (by rw [hf,map_add,map_add,hf,hf])
      map_mul' x y := hi (by rw [hf,map_mul,map_mul,hf,hf]) }
  refine ⟨g,?_,fun a => hi ((hf _).trans (hu a))⟩
  intro x y hxy
  exact Subtype.ext (u.injective ((hf x).symm.trans ((congrArg i hxy).trans (hf y))))

abbrev seriesPoly (e : B →+* O) : B[X] →+* Gauss O :=
  (into O).comp (coeToPowerSeries.ringHom.comp (mapRingHom e))

def formal (R : Type u) [CommRing R] [Algebra B[X] R] [Algebra R L] (e : B →+* O)
    (u : L →+* FractionRing O⟦X⟧) : Prop :=
  ∀ f : B[X], u (base (R:=R) f) = algebraMap O⟦X⟧ _ (f.map e)

theorem dvr_closed (T : Type u) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] :
    IsIntegrallyClosed T := by infer_instance

theorem formal.lift (M : Submonoid B[X]) [IsLocalization M R]
    {v : Ideal B} [v.IsMaximal] (hv : ∀ f ∈ M, f.map (Ideal.Quotient.mk v) ≠ 0)
    {e : B →+* O} {u : L →+* FractionRing O⟦X⟧} (hu : formal R e u)
    {j : B ⧸ v →+* ResidueField O} (hd : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)) :
    ∃ g : integralClosure R L →+* Gauss O, Injective g ∧ agreesAt R e g := by
  letI := Ideal.Quotient.field v
  haveI := gauss_dvr O
  have ha (a : M) : IsUnit (seriesPoly e a) := by
    by_contra h
    have hh := (gaussMap_zero _).mpr h
    change gaussMap O (into O ((a:B[X]).map e)) = 0 at hh
    rw [gaussMap_poly e _ j hd] at hh
    exact hv a a.2 ((map_eq_zero_iff _ (powerMap_injective j)).mp hh)
  let s : R →+* Gauss O := IsLocalization.lift ha
  let i := algebraMap (Gauss O) (FractionRing (Gauss O))
  have hi : Injective (i.comp (into O)) := (IsFractionRing.injective (Gauss O) _).comp into_injective
  let U := (IsFractionRing.lift hi).comp u
  have hU : U.comp (algebraMap R L) = i.comp s := by
    refine IsLocalization.ringHom_ext M ?_
    apply RingHom.ext
    intro f
    change IsFractionRing.lift hi (u (base (R:=R) f)) = i (IsLocalization.lift ha (algebraMap B[X] R f))
    rw [hu,IsFractionRing.lift_algebraMap,IsLocalization.lift_eq]
    rfl
  haveI := dvr_closed (Gauss O)
  obtain ⟨g,hg,hh⟩ := integral_lift s U (RingHom.congr_fun hU)
  refine ⟨g,hg,fun f => ?_⟩
  change g (algebraMap R _ (algebraMap B[X] R f)) = _
  rw [hh]
  exact IsLocalization.lift_eq ha f

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
variable [Algebra K E] [Algebra R E] [IsScalarTower R K E]

/-- A Taylor embedding of a field over the rational line into the fraction
field of a ring of formal power series with unramified coefficients. -/
structure Branch (R K L : Type u) [CommRing R] [Field K] [Field L]
    [Algebra B[X] R] [Algebra R K] [Algebra K L] (v : Ideal B) [v.IsMaximal] where
  O : Type u
  [ring : CommRing O]
  [domain : IsDomain O]
  [valuation : IsDiscreteValuationRing O]
  e : B →+* O
  j : B ⧸ v →+* ResidueField O
  residual : ∀ x, residue O (e x) = j (Ideal.Quotient.mk v x)
  c : B
  uniformizer : Irreducible (e c)
  u : L →+* FractionRing O⟦X⟧
  value : ∀ t : B[X], u (algebraMap K L (base (R:=R) t)) = algebraMap O⟦X⟧ _ (t.map e)

attribute [instance] Branch.ring Branch.domain Branch.valuation

def Expands (R K : Type u) [CommRing R] [Field K]
    [Algebra B[X] R] [Algebra R K] [Algebra K E] (v : Ideal B) [v.IsMaximal] (x : E) : Prop :=
  ∃ L : IntermediateField K E, FiniteDimensional K L ∧ IsGalois K L ∧
    x ∈ L ∧ Nonempty (Branch R K L v)

theorem Expands.fixed (M : Submonoid B[X]) [IsLocalization M R]
    (hi : Injective (algebraMap B[X] R))
    {v : Ideal B} [v.IsMaximal] [Finite (B ⧸ v)] {x : E} (h : Expands R K v x)
    (Q : Ideal (integralClosure R E)) [Q.IsPrime]
    (hv : ∀ q : B[X], base (R:=R) q ∈ Q ↔ q.map (Ideal.Quotient.mk v) = 0)
    (σ : E ≃ₐ[K] E) (hσ : Inertia Q σ) : σ x = x := by
  obtain ⟨L,hf,hG,hx,⟨T⟩⟩ := h
  have hm (f : B[X]) (he : f ∈ M) : f.map (Ideal.Quotient.mk v) ≠ 0 := by
    intro h
    exact ((inferInstance : Q.IsPrime).ne_top (Q.eq_top_of_isUnit_mem
      ((hv f).mpr h) ((IsLocalization.map_units R (⟨f,he⟩ : M)).map (algebraMap R (integralClosure R E)))))
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  haveI : IsScalarTower R K L := .of_algebraMap_eq' rfl
  haveI : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply R K E x).trans
      (IsScalarTower.algebraMap_apply K L E (algebraMap R K x))
  have ht : formal R T.e T.u := T.value
  obtain ⟨g,hi',hg⟩ := ht.lift M hm T.residual
  exact generic_inertia M hi hg hi' T.residual T.c T.uniformizer Q hv σ hσ (⟨x,hx⟩ : L)

end Purity.Taylor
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
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
variable [Algebra K E] [Algebra R E] [IsScalarTower R K E]

variable {S : Type u} [CommRing S] [IsDomain S] [Algebra R S] [Algebra S K]
    [IsFractionRing S K] [Algebra S E] [IsScalarTower R S E] [IsScalarTower S K E]
    [Algebra S A]

def bounded (R K S A E : Type u) [CommRing R] [Field K] [CommRing S] [CommRing A] [Field E]
    [Algebra B[X] R] [Algebra R K] [Algebra S A] [Algebra S E] [Algebra K E]
    (M : Submonoid B[X]) : Prop :=
  ∀ v : Ideal B, ∀ [v.IsMaximal], (∀ q ∈ M, q.map (Ideal.Quotient.mk v) ≠ 0) →
    ∀ (χ : A →ₐ[S] E) a, Expands R K v (χ a)

theorem bounded.reduction {D : Type u} [CommRing D] [Algebra S D] (M : Submonoid B[X]) [IsLocalization M R]
    (hi : Injective (algebraMap B[X] R)) (hfin : ∀ v : Ideal B, v.IsMaximal → Finite (B ⧸ v))
    (h : bounded R K S D E M) :
    GoodReduction (S := S) (algebraMap B[X] R) D E := by
  intro Q hQ hv g hg χ a
  obtain ⟨v,hv,hv'⟩ := hv
  haveI := hfin v hv
  have hm (f : B[X]) (he : f ∈ M) : f.map (Ideal.Quotient.mk v) ≠ 0 := by
    intro h'
    exact hQ.ne_top (Q.eq_top_of_isUnit_mem ((hv' f).mpr h')
      ((IsLocalization.map_units R (⟨f,he⟩ : M)).map (algebraMap R (integralClosure R E))))
  have hc : g.toRingEquiv.toRingHom.comp (algebraMap K E) = algebraMap K E := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro s
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply S K E]
    exact g.commutes s
  let u : E ≃ₐ[K] E := { g.toRingEquiv with commutes' := DFunLike.congr_fun hc }
  exact (h v hm χ a).fixed M hi Q hv' u hg

end Purity.Taylor
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Taylor.bounded.reduction

end
