import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Etale.Pi


-- PencilRegular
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
open Module Submodule IsLocalRing
namespace Purity
universe z
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {S : Type v} [CommRing S] [Algebra R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem free_of_reduction {N : Type z} [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [Free S N] [Module.Finite S N]
    (hs : Surjective (algebraMap R S)) {t : R}
    (ht : t ∈ maximalIdeal R) (hπ : ∀ x : R, algebraMap R S x = 0 → ∃ r, x = t * r)
    (hinj : ∀ x : M, t • x = 0 → x = 0)
    (f : M →ₗ[R] N) (hf : Surjective f) (hdiv : ∀ x, f x = 0 → ∃ y, x = t • y) : Free R M := by
  let ι := Free.ChooseBasisIndex S N
  let B : Basis ι S N := Free.chooseBasis S N
  choose v hv using fun i => hf (B i)
  let φ := Fintype.linearCombination R v
  have hφ (x : ι → R) : f (φ x) = ∑ i, algebraMap R S (x i) • B i := by
    simp only [φ, Fintype.linearCombination_apply, map_sum, map_smul, hv, IsScalarTower.algebraMap_smul]
  have hj : maximalIdeal R ≤ Ideal.jacobson (⊥ : Ideal R) := by
    rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have sur : Surjective φ := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    apply le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj
    intro x _
    choose r hr using fun i => hs (B.repr (f x) i)
    obtain ⟨y, hy⟩ := hdiv (x - φ r) (by
      rw [map_sub, hφ]
      simp only [hr, B.sum_repr, sub_self])
    exact mem_sup.mpr ⟨φ r, ⟨r, rfl⟩, t • y, smul_mem_smul ht mem_top,
      by rw [← hy, add_sub_cancel]⟩
  have inj : Injective φ := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _) ?_ hj
    intro x hx
    have hz := (hφ x).symm.trans (by rw [LinearMap.mem_ker.mp hx, map_zero])
    have hz' := Fintype.linearIndependent_iff.mp B.linearIndependent _ hz
    choose y hy using fun i => hπ (x i) (hz' i)
    have hxy : x = t • y := funext hy
    rw [hxy] at hx ⊢
    apply smul_mem_smul ht
    apply LinearMap.mem_ker.mpr
    apply hinj
    rw [← map_smul]
    exact hx
  exact Free.of_equiv (LinearEquiv.ofBijective φ ⟨inj, sur⟩)
end Purity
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
open Module Submodule IsLocalRing
namespace Purity
universe z
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {S : Type v} [CommRing S] [Algebra R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem free_dual_of_parameter (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsDomain R] [IsDomain S] [IsPrincipalIdealRing S]
    (hs : Surjective (algebraMap R S)) {t : R}
    (hne : t ≠ 0) (ht : t ∈ maximalIdeal R)
    (hπ : ∀ x : R, algebraMap R S x = 0 → ∃ r, x = t * r) :
    Free R (M →ₗ[R] R) := by
  let N : Submodule S (M → S) :=
    { carrier := { g | ∃ x : M →ₗ[R] R, ∀ m, algebraMap R S (x m) = g m }
      zero_mem' := ⟨0, fun m => map_zero _⟩
      add_mem' := by
        rintro g h ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, fun m => by simp only [LinearMap.add_apply, map_add, hx, hy, Pi.add_apply]⟩
      smul_mem' := by
        rintro s g ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := hs s
        exact ⟨r • x, fun m => by simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hx,
          Pi.smul_apply]⟩ }
  let f : (M →ₗ[R] R) →ₗ[R] N :=
    { toFun := fun x => ⟨fun m => algebraMap R S (x m), x, fun _ => rfl⟩
      map_add' := fun x y => Subtype.ext (funext fun m => map_add _ _ _)
      map_smul' := fun r x => Subtype.ext (funext fun m =>
        (map_mul (algebraMap R S) r (x m)).trans (Algebra.smul_def r (algebraMap R S (x m))).symm) }
  have sur : Surjective f := by
    rintro ⟨g, x, hx⟩
    exact ⟨x, Subtype.ext (funext hx)⟩
  haveI : Module.Finite R N := Module.Finite.of_surjective f sur
  haveI : Module.Finite S N := Module.Finite.of_restrictScalars_finite R S N
  apply free_of_reduction hs ht hπ (fun _ h => (smul_eq_zero.mp h).resolve_left hne) f sur
  intro x hx
  choose g hg using fun m => hπ (x m)
    (congrArg (fun n : N => n.val m) hx)
  let y : M →ₗ[R] R :=
    { toFun := g
      map_add' := fun a b => by
        apply mul_left_cancel₀ hne
        rw [mul_add, ← hg, ← hg, ← hg, map_add]
      map_smul' := fun r a => by
        apply mul_left_cancel₀ hne
        change t * g (r • a) = t * (r * g a)
        rw [mul_left_comm, ← hg, ← hg, map_smul, smul_eq_mul] }
  exact ⟨y, LinearMap.ext hg⟩

def RegularParameters (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsPrincipalIdealRing R ∨ ∃ t : R, t ≠ 0 ∧ t ∈ maximalIdeal R ∧
    IsDomain (R ⧸ Ideal.span {t}) ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {t})

theorem RegularParameters.free_dual [IsDomain R] (h : RegularParameters R) :
    Free R (M →ₗ[R] R) := by
  rcases h with h | ⟨t, hne, ht, hdom, hpid⟩
  · infer_instance
  · let I := Ideal.span {t}
    apply free_dual_of_parameter M (S := R ⧸ I) (Ideal.Quotient.mk_surjective) hne ht
    intro x hx
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
end Purity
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
open Module Submodule IsLocalRing
namespace Purity
universe z
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {S : Type v} [CommRing S] [Algebra R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]

def ArithmeticSurface (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsMaximal], RegularParameters (Localization.AtPrime P)

omit [IsLocalRing R] in
theorem ArithmeticSurface.projective_dual [IsDomain R] (h : ArithmeticSurface R) :
    Module.Projective R (M →ₗ[R] R) := by
  haveI := Module.finitePresentation_of_finite R M
  haveI := Module.finitePresentation_of_finite R (M →ₗ[R] R)
  let Rp (P : Ideal R) [P.IsMaximal] := Localization.AtPrime P
  let Mp (P : Ideal R) [P.IsMaximal] := LocalizedModule P.primeCompl M →ₗ[Rp P] Rp P
  apply Module.projective_of_localization_maximal' (M := M →ₗ[R] R) Rp Mp
    (fun P _ => IsLocalizedModule.mapExtendScalars P.primeCompl
       (LocalizedModule.mkLinearMap P.primeCompl M) (Algebra.linearMap R (Rp P)) (Rp P))
    (inst := fun P _ => Module.FinitePresentation.isLocalizedModule_mapExtendScalars P.primeCompl
       (LocalizedModule.mkLinearMap P.primeCompl M) (Algebra.linearMap R (Rp P)) (Rp P))
  intro P hP
  haveI : IsDomain (Rp P) := IsLocalization.isDomain_of_local_atPrime inferInstance
  haveI : IsNoetherianRing (Rp P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI : Free (Rp P) (Mp P) :=
    (h P).free_dual (M := LocalizedModule P.primeCompl M)
  infer_instance
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.ArithmeticSurface.projective_dual

end


-- PencilArithmeticSurface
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

/-- Every element is a fraction of images and the denominator maps to a unit. -/
def Fractional (f : A →+* B) : Prop :=
  ∀ x, ∃ a b, IsUnit (f b) ∧ x * f b = f a

theorem Fractional.localization (M : Submonoid A) [Algebra A B] [IsLocalization M B] :
    Fractional (algebraMap A B) := by
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M x
  exact ⟨a,b, IsLocalization.map_units B b,h⟩

theorem Fractional.comp {f : A →+* B} {g : B →+* S}
    (hg : Fractional g) (hf : Fractional f) : Fractional (g.comp f) := by
  intro x
  obtain ⟨y,z,hz,h⟩ := hg x
  obtain ⟨a,b,hb,hy⟩ := hf y
  obtain ⟨c,d,hd,hz'⟩ := hf z
  refine ⟨a * d,c * b,?_,?_⟩
  · simp only [RingHom.comp_apply, map_mul]
    rw [← hz', map_mul]
    exact (hz.mul (hd.map g)).mul (hb.map g)
  · simp only [RingHom.comp_apply, map_mul]
    rw [← hz', ← hy, map_mul, map_mul]
    calc
      _ = x * g z * g (f b) * g (f d) := by simp only [mul_assoc, mul_comm (g (f d)) (g (f b))]
      _ = _ := by rw [h]

theorem principal_of_fractions [IsPrincipalIdealRing A] (f : A →+* B)
    (h : ∀ x, ∃ a b, IsUnit b ∧ x * b = f a) : IsPrincipalIdealRing B := by
  constructor
  intro J
  let I := Ideal.comap f J
  let a := IsPrincipal.generator I
  have ha : a ∈ I := IsPrincipal.generator_mem I
  refine ⟨f a, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr ha)⟩
  intro x hx
  obtain ⟨r,b,hb,hr⟩ := h x
  have hr' : r ∈ I := by
    show f r ∈ J
    rw [← hr]
    exact Ideal.mul_mem_right b J hx
  rw [← Ideal.span_singleton_generator I, Ideal.mem_span_singleton] at hr'
  change x ∈ Ideal.span {f a}
  rw [Ideal.mem_span_singleton, ← hb.dvd_mul_right, hr]
  exact map_dvd f hr'

theorem Fractional.expand {f : A →+* B} {i : A →+* S} [IsPrincipalIdealRing S]
    (hf : Fractional f) (g : S →+* B) (hgi : g.comp i = f) : IsPrincipalIdealRing B := by
  apply principal_of_fractions g
  intro x
  obtain ⟨a,b,hb,ha⟩ := hf x
  exact ⟨i a, f b, hb, ha.trans (DFunLike.congr_fun hgi a).symm⟩
end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

theorem Fractional.quotient {f : A →+* B} (hf : Fractional f) (I : Ideal B) :
    Fractional ((Ideal.Quotient.mk I).comp f) := by
  refine Fractional.comp ?_ hf
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y, 1, by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]⟩

theorem Fractional.extend_constants {f : A[X] →+* B}
    (hf : Fractional f) [Field S] (i : A →+* S) (g : S →+* B)
    (hgi : ∀ a, g (i a) = f (C a)) : IsPrincipalIdealRing B := by
  apply hf.expand (i := mapRingHom i) (eval₂RingHom g (f X))
  apply Polynomial.ringHom_ext
  · intro a
    change eval₂ g (f X) ((C a).map i) = _
    rw [map_C, eval₂_C, hgi]
  · change eval₂ g (f X) (X.map i) = _
    rw [map_X, eval₂_X]

variable [IsDomain A] [IsLocalRing B]

theorem Fractional.generic {f : A[X] →+* B} (hf : Fractional f)
    (h : (maximalIdeal B).comap (f.comp C) = ⊥) : IsPrincipalIdealRing B := by
  have hunit (x : A⁰) : IsUnit (f.comp C x) := by
    by_contra hx
    have hx' : (x : A) ∈ (maximalIdeal B).comap (f.comp C) := hx
    rw [h] at hx'
    exact nonZeroDivisors.ne_zero x.2 hx'
  exact hf.extend_constants (algebraMap A (FractionRing A)) (IsLocalization.lift hunit)
    (fun a => IsLocalization.lift_eq hunit a)

theorem constant_power_parameter [IsDedekindDomain A] {f : A →+* B}
    (hinj : Injective f) (v : Ideal A) [v.IsPrime]
    (hv : v ≠ ⊥) (he : v = (maximalIdeal B).comap f) :
    ∃ a : A, f a ≠ 0 ∧ a ∈ v ∧ (∀ x ∈ v, f a ∣ f x) ∧
      ∀ c, c ≠ 0 → ∃ n : ℕ, f c ∣ f a ^ n := by
  let R := Localization.AtPrime v
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hv R
  let t := IsPrincipal.generator (maximalIdeal R)
  have ht : t ∈ maximalIdeal R := IsPrincipal.generator_mem _
  obtain ⟨⟨a,b⟩, ha⟩ := IsLocalization.surj v.primeCompl t
  have hunit (x : v.primeCompl) : IsUnit (f x) := by
    by_contra hx
    exact x.2 (he.symm ▸ (show (x : A) ∈ (maximalIdeal B).comap f from hx))
  let g : R →+* B := IsLocalization.lift hunit
  have hg (x : A) : g (algebraMap A R x) = f x := IsLocalization.lift_eq hunit x
  change t * algebraMap A R b.val = algebraMap A R a at ha
  have hdiv (x : A) (hx : x ∈ v) : f a ∣ f x := by
    rw [← hg, ← hg, ← ha, map_mul, hg, (hunit b).mul_right_dvd] 
    apply _root_.map_dvd g
    rw [← Ideal.mem_span_singleton, Ideal.span_singleton_generator]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R v x).mpr hx
  refine ⟨a, ?_, ?_, hdiv, ?_⟩
  · obtain ⟨x,hx,hx0⟩ := v.ne_bot_iff.mp hv
    intro h0
    have hxx := hdiv x hx
    rw [h0, zero_dvd_iff] at hxx
    exact hx0 (hinj (hxx.trans (map_zero f).symm))
  · apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R v a).mp
    rw [← ha]
    exact Ideal.mul_mem_right _ _ ht
  · intro c hc
    have hc' := (map_ne_zero_iff (algebraMap A R)
      (IsLocalization.injective R v.primeCompl_le_nonZeroDivisors)).mpr hc
    have hirr : Irreducible t :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr
        (Ideal.span_singleton_generator _).symm
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hirr
    use n
    rw [← hg, ← hg, ← ha, ← map_pow]
    apply _root_.map_dvd g
    rw [hu, mul_pow, u.isUnit.mul_left_dvd]
    exact dvd_mul_right _ _

theorem constant_parameter [IsDedekindDomain A] {f : A →+* B}
    (hinj : Injective f) (v : Ideal A) [v.IsPrime]
    (hv : v ≠ ⊥) (he : v = (maximalIdeal B).comap f) :
    ∃ a : A, f a ≠ 0 ∧ a ∈ v ∧ ∀ x ∈ v, f a ∣ f x := by
  obtain ⟨a,ha,hv',hd,_⟩ := constant_power_parameter hinj v hv he
  exact ⟨a,ha,hv',hd⟩

end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

theorem Fractional.prime {f : A →+* B} (hf : Fractional f)
    [IsDomain S] (g : A →+* S) {t : B} (hne : t ≠ 0) (hnu : ¬ IsUnit t)
    (h : ∀ a, t ∣ f a ↔ g a = 0) : Prime t := by
  refine ⟨hne,hnu,?_⟩
  intro x y hxy
  obtain ⟨a,b,hb,ha⟩ := hf x
  obtain ⟨c,d,hd,hc⟩ := hf y
  rw [← hb.dvd_mul_right, ← hd.dvd_mul_right (b := y), ha, hc, h, h, ← mul_eq_zero, ← map_mul,
    ← h, map_mul, ← ha, ← hc, mul_mul_mul_comm]
  exact hxy.trans (dvd_mul_right _ _)

variable [IsLocalRing B]

theorem Fractional.vertical_prime {f : A[X] →+* B} (hf : Fractional f) (hi : Injective f)
    (v : Ideal A) [v.IsMaximal] {a : A}
    (h0 : f (C a) ≠ 0) (hva : a ∈ v)
    (ht : f (C a) ∈ maximalIdeal B)
    (hd : ∀ x ∈ v, f (C a) ∣ f (C x)) : 
    Prime (f (C a)) ∧ ∀ p, f (C a) ∣ f p ↔ p.map (Ideal.Quotient.mk v) = 0 := by
  let π := Ideal.Quotient.mk v
  let g := mapRingHom π
  let t := f (C a)
  have hdiv (p : A[X]) (hp : g p = 0) : t ∣ f p := by
    rw [p.as_sum_range_C_mul_X_pow, _root_.map_sum]
    refine Finset.dvd_sum fun i _ => ?_
    rw [map_mul]
    apply dvd_mul_of_dvd_left
    apply hd
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (p.coeff i) = 0
    change p.map π = 0 at hp
    rw [← coeff_map, hp, coeff_zero]
  have hnu : ¬ IsUnit t := ht
  have hiff (p : A[X]) : t ∣ f p ↔ g p = 0 := by
    refine ⟨?_,hdiv p⟩
    rintro ⟨x, hx⟩
    obtain ⟨r,q,hq,hr⟩ := hf x
    have hq' : g q ≠ 0 := fun h => hnu (isUnit_of_dvd_unit (hdiv q h) hq)
    have he : p * q = C a * r := by
      apply hi
      rw [map_mul, hx, map_mul, ← hr, mul_assoc]
    have hπ : g (C a) = 0 := by
      change (C a).map π = 0
      rw [map_C, show π a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hva, map_zero]
    apply (mul_eq_zero.mp _).resolve_right hq'
    rw [← map_mul, he, map_mul, hπ, zero_mul]
  exact ⟨hf.prime g h0 hnu hiff,hiff⟩

theorem Fractional.vertical {f : A[X] →+* B} (hf : Fractional f) (hi : Injective f)
    (v : Ideal A) [v.IsMaximal] {a : A}
    (h0 : f (C a) ≠ 0) (hva : a ∈ v)
    (ht : f (C a) ∈ maximalIdeal B)
    (hd : ∀ x ∈ v, f (C a) ∣ f (C x)) : RegularParameters B := by
  let π := Ideal.Quotient.mk v
  let t := f (C a)
  have hpt : Prime t := (hf.vertical_prime hi v h0 hva ht hd).1
  let I := Ideal.span {t}
  haveI : I.IsPrime := (Ideal.span_singleton_prime h0).mpr hpt
  refine Or.inr ⟨t,h0,ht,Ideal.Quotient.isDomain I,?_⟩
  let θ : A →+* B ⧸ I := ((Ideal.Quotient.mk I).comp f).comp C
  have hθ : ∀ x ∈ v, θ x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd x hx))
  letI := Ideal.Quotient.field v
  exact (hf.quotient I).extend_constants π (Ideal.Quotient.lift v θ hθ) fun _ => rfl
end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

variable [IsDomain A] [IsDedekindDomain A]

theorem Fractional.parameters [IsLocalRing B] {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) : RegularParameters B := by
  let v := (maximalIdeal B).comap (f.comp C)
  by_cases hv : v = ⊥
  · exact Or.inl (hf.generic hv)
  have hv' : v.IsPrime := Ideal.comap_isPrime _ _
  haveI : v.IsMaximal := hv'.isMaximal hv
  obtain ⟨a, ha, hmem, hdiv⟩ := constant_parameter (f := f.comp C)
    (hi.comp C_injective) v hv rfl
  exact hf.vertical hi v ha hmem hmem hdiv

theorem Fractional.surface [IsDomain B] {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) : ArithmeticSurface B := by
  intro P _
  apply ((Fractional.localization P.primeCompl (B := Localization.AtPrime P)).comp hf).parameters
  exact (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors).comp hi

theorem open_surface (d : A[X]) (hd : d ≠ 0) [Algebra A[X] B] [IsLocalization.Away d B] :
    ArithmeticSurface B := by
  have h : Submonoid.powers d ≤ A[X]⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd)
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors A[X] h
  exact (Fractional.localization (Submonoid.powers d)).surface (IsLocalization.injective B h)

theorem open_projective_dual (d : A[X]) (hd : d ≠ 0) [Algebra A[X] B]
    [IsLocalization.Away d B] {N : Type w} [AddCommGroup N] [Module B N] [Module.Finite B N] :
    Module.Projective B (N →ₗ[B] B) := by
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors A[X]
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  haveI : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Submonoid.powers d) B inferInstance
  exact (open_surface (B := B) d hd).projective_dual
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.open_projective_dual

end


-- PencilFormalEtale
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

/-- A finite expression for the separability idempotent, using arbitrary linear
test maps to avoid changing universes in the infinitesimal lifting lemma. -/
structure Splitting (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {ι : Type v} [Fintype ι] (X Y : ι → A) : Prop where
  unit : ∑ i, X i * Y i = 1
  balance : ∀ {B : Type u} [CommRing B] [Algebra R B] (f g : A →ₗ[R] B) (x : A),
    ∑ i, f (x * X i) * g (Y i) = ∑ i, f (X i) * g (x * Y i)

theorem ideal_square_zero {I : Ideal B} (hI : I ^ 2 = ⊥) {a b : B}
    (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rw [← pow_two, hI] at h
  exact h

theorem lift_unit {I : Ideal B} (hI : I ^ 2 = ⊥) {b : B}
    (h : Ideal.Quotient.mk I b = 1) : IsUnit b := by
  have hb : 1 - b ∈ I := Ideal.Quotient.eq.mp ((map_one _).trans h.symm)
  have hn : IsNilpotent (1 - b) :=
    ⟨2, by rw [pow_two]; exact ideal_square_zero hI hb hb⟩
  simpa using hn.isUnit_one_sub

variable {X Y : ι → A}

theorem Splitting.unique (E : Splitting R X Y)
    {I : Ideal B} (hI : I ^ 2 = ⊥) {f g : A →ₐ[R] B}
    (h : (Ideal.Quotient.mkₐ R I).comp f = (Ideal.Quotient.mkₐ R I).comp g) : f = g := by
  let u := ∑ i, f (X i) * g (Y i)
  have hu : IsUnit u := by
    apply lift_unit hI
    change (Ideal.Quotient.mkₐ R I) u = 1
    have he (x : A) : (Ideal.Quotient.mkₐ R I) (f x) =
        (Ideal.Quotient.mkₐ R I) (g x) := DFunLike.congr_fun h x
    simp only [u, map_sum, map_mul, he]
    simpa only [map_sum, map_mul, map_one] using
      congrArg (fun a => (Ideal.Quotient.mkₐ R I) (g a)) E.unit
  ext x
  apply hu.mul_left_cancel
  have e := E.balance f.toLinearMap g.toLinearMap x
  simpa only [AlgHom.toLinearMap_apply, map_mul, u, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm, mul_comm] using e
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

/-- Average the right-translate of a linear lift over the diagonal. -/
def average (X Y : ι → A) (L : A →ₗ[R] B) : A →ₗ[R] B :=
  ∑ i, (L (X i)) • (L.comp (LinearMap.mulRight R (Y i)))

variable {X Y : ι → A} {L : A →ₗ[R] B} {I : Ideal B} {f : A →ₐ[R] B ⧸ I}

theorem average_apply (x : A) : average X Y L x = ∑ i, L (X i) * L (x * Y i) := by
  simp only [average, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulRight_apply]

theorem Splitting.average_mod (E : Splitting R X Y)
    (hL : ∀ x, Ideal.Quotient.mk I (L x) = f x) (x : A) :
    Ideal.Quotient.mk I (average X Y L x) = f x := by
  rw [average_apply, map_sum]
  simp only [map_mul, hL]
  calc
    _ = f x * f (∑ i, X i * Y i) := by
      simp only [map_sum, map_mul, Finset.mul_sum, mul_left_comm]
    _ = f x := by rw [E.unit, map_one, mul_one]

theorem Splitting.quadratic (E : Splitting R X Y) (hI : I ^ 2 = ⊥)
    (hL : ∀ x, Ideal.Quotient.mk I (L x) = f x) (x y : A) :
    average X Y L (x * y) - average X Y L x * L y - L x * average X Y L y +
        L x * average X Y L 1 * L y = 0 := by
  have hd (a b : A) : L (a * b) - L a * L b ∈ I := by
    apply Ideal.Quotient.eq.mp
    simp only [hL, map_mul]
  have eq (z : A) :
      ∑ i, L (x * X i) * L (z * Y i) = average X Y L (x * z) := by
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, average_apply, mul_assoc,
      mul_left_comm, mul_comm] using E.balance L (L.comp (LinearMap.mulLeft R z)) x
  have eqx : ∑ i, L (x * X i) * L (Y i) = average X Y L x :=
    (E.balance L L x).trans (average_apply _).symm
  rw [← eq y, ← eqx, average_apply, average_apply]
  simp only [one_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = (L (x * X i) - L x * L (X i)) * (L (y * Y i) - L y * L (Y i)) := by ring
    _ = 0 := ideal_square_zero hI (hd _ _) (hd _ _)
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

variable {X Y : ι → A}

theorem Splitting.lift [Module.Projective R A] (E : Splitting R X Y)
    {I : Ideal B} (hI : I ^ 2 = ⊥) (f : A →ₐ[R] B ⧸ I) :
    ∃ F : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp F = f := by
  obtain ⟨L,hL⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R I).toLinearMap
    f.toLinearMap (Ideal.Quotient.mkₐ_surjective R I)
  have hl (x : A) : Ideal.Quotient.mk I (L x) = f x := DFunLike.congr_fun hL x
  let F : A →ₗ[R] B := average X Y L + (1 - average X Y L 1) • L
  have e (x : A) : F x = average X Y L x + (1 - average X Y L 1) * L x := rfl
  have hF (x : A) : Ideal.Quotient.mk I (F x) = f x := by
    rw [e, map_add, map_mul, map_sub, map_one, E.average_mod hl, E.average_mod hl, map_one,
      sub_self, zero_mul, add_zero]
  have hd (x : A) : F x - L x ∈ I := Ideal.Quotient.eq.mp ((hF x).trans (hl x).symm)
  have hmul (x y : A) : F (x * y) = F x * F y := by
    apply sub_eq_zero.mp
    calc
      _ = (average X Y L (x * y) - average X Y L x * L y - L x * average X Y L y +
        L x * average X Y L 1 * L y) - (F x - L x) * (F y - L y) -
          (1 - average X Y L 1) * (L x * L y - L (x * y)) := by
        simp only [e]
        ring
      _ = 0 := by
        have h1 : 1 - average X Y L 1 ∈ I :=
          Ideal.Quotient.eq.mp (by rw [map_one, E.average_mod hl, map_one])
        have h2 : L x * L y - L (x * y) ∈ I :=
          Ideal.Quotient.eq.mp (by simp only [map_mul,hl])
        rw [E.quadratic hI hl, ideal_square_zero hI (hd x) (hd y), ideal_square_zero hI h1 h2,
          sub_zero, sub_zero]
  have h1 : F 1 = 1 := by
    apply (lift_unit hI ((hF 1).trans (map_one _))).mul_left_cancel
    rw [← hmul, one_mul, mul_one]
  exact ⟨AlgHom.ofLinearMap F h1 hmul, AlgHom.ext hF⟩

theorem Splitting.formally_etale [Module.Projective R A] (E : Splitting R X Y) :
    Algebra.FormallyEtale R A :=
  ⟨fun _ _ _ _ hI => ⟨fun _ _ h => E.unique hI h, E.lift hI⟩⟩

theorem Splitting.etale [Module.Projective R A] [Module.Finite R A] [IsNoetherianRing R]
    (E : Splitting R X Y) : Algebra.Etale R A :=
  ⟨E.formally_etale, Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType _)⟩
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Splitting.etale

end


-- PencilPerfectTrace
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

def pair (T : A →ₗ[R] R) : A →ₗ[R] (A →ₗ[R] R) where
  toFun := fun x => T.comp (LinearMap.mulLeft R x)
  map_add' := fun x y => by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, add_mul, map_add,
      LinearMap.add_apply]
  map_smul' := fun c x => by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

theorem pair_apply (T : A →ₗ[R] R) (x y : A) : pair T x y = T (x * y) := rfl

/-- Two dual frames for a finite projective algebra. -/
structure Frames (T : A →ₗ[R] R) (X Y : ι → A) : Prop where
  left : ∀ a, ∑ i, T (Y i * a) • X i = a
  right : ∀ a, ∑ i, T (X i * a) • Y i = a

theorem frames_of_perfect [Module.Projective R A] [Module.Finite R A] {T : A →ₗ[R] R}
    (h : Bijective (pair T)) : ∃ (n : ℕ) (X Y : Fin n → A), Frames T X Y := by
  obtain ⟨n,X,hX⟩ := Module.Finite.exists_fin (R := R) (M := A)
  let s := Fintype.linearCombination R X
  have hs : Surjective s := LinearMap.range_eq_top.mp ((Fintype.range_linearCombination _ _).trans hX)
  obtain ⟨u,hu⟩ := Module.projective_lifting_property s LinearMap.id hs
  choose Y hY using fun i => h.2 ((LinearMap.proj i).comp u)
  have he (a : A) : ∑ i, T (Y i * a) • X i = a := by
    simp only [← pair_apply, hY, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← Fintype.linearCombination_apply]
    exact DFunLike.congr_fun hu a
  refine ⟨n, X, Y, he, fun a => h.1 (LinearMap.ext fun b => ?_)⟩
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pair_apply, smul_eq_mul]
  calc
    _ = pair T a (∑ i, T (Y i * b) • X i) := by
      simp only [map_sum, map_smul, pair_apply, smul_eq_mul, mul_comm]
    _ = _ := by rw [he, pair_apply]

variable {T : A →ₗ[R] R} {X Y : ι → A}

theorem Frames.balance (E : Frames T X Y) (f g : A →ₗ[R] B) (x : A) :
    ∑ i, f (x * X i) * g (Y i) = ∑ i, f (X i) * g (x * Y i) := by
  calc
    _ = ∑ i, ∑ j, T (Y j * (x * X i)) • (f (X j) * g (Y i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => arg 1; rw [← E.left (x * X i)]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => arg 2; rw [← E.right (x * Y j)]
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, mul_left_comm, mul_comm,
        mul_assoc]
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

variable {T : A →ₗ[R] R} {X Y : ι → A}
    {F : Type u} [Field F] [Algebra R F] {J : Type w} [Fintype J]

theorem Frames.distinct (E : Frames T X Y) (f g : A →ₐ[R] F) (hfg : f ≠ g) :
    ∑ i, f (X i) * g (Y i) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ g a := by
    by_contra! h
    exact hfg (AlgHom.ext h)
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ha)
  rw [sub_mul, sub_eq_zero]
  simpa only [AlgHom.toLinearMap_apply, map_mul, Finset.mul_sum, mul_left_comm, mul_assoc,
    mul_comm] using E.balance f.toLinearMap g.toLinearMap a

theorem Frames.trace_unit (E : Frames T X Y) {f : J → A →ₐ[R] F} (hi : Injective f)
    (h : ∀ a, algebraMap R F (T a) = ∑ j, f j a) (j : J) :
    f j (∑ i, X i * Y i) = 1 := by
  have e : 1 = ∑ i, ∑ k, f j (X i) * f k (Y i) := by
    have h1 := congrArg (f j) (E.left 1)
    simp only [map_one, mul_one, map_sum, map_smul] at h1
    simp only [Algebra.smul_def, h, Finset.sum_mul] at h1
    simpa only [mul_comm] using h1.symm
  rw [Finset.sum_comm, Fintype.sum_eq_single j] at e
  · simpa only [map_sum, map_mul] using e.symm
  · exact fun k hk => E.distinct _ _ (hi.ne hk.symm)

theorem Frames.splitting (E : Frames T X Y) {f : J → A →ₐ[R] F} (hi : Injective f)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b)
    (h : ∀ a, algebraMap R F (T a) = ∑ j, f j a) : Splitting R X Y :=
  ⟨hsep _ _ fun j => (E.trace_unit hi h j).trans (map_one _).symm, fun a b x => E.balance a b x⟩

theorem etale_of_perfect [Module.Finite R A] [IsNoetherianRing R]
    [Module.Projective R (A →ₗ[R] R)] (ht : Bijective (pair T))
    {f : J → A →ₐ[R] F} (hi : Injective f)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b)
    (h : ∀ a, algebraMap R F (T a) = ∑ j, f j a) :
    Module.Projective R A ∧ Algebra.Etale R A := by
  haveI := Module.Projective.of_equiv (LinearEquiv.ofBijective _ ht).symm
  obtain ⟨n,X,Y,E⟩ := frames_of_perfect ht
  exact ⟨inferInstance, (E.splitting hi hsep h).etale⟩
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u} [CommRing B] [Algebra R B] {ι : Type v} [Fintype ι]

variable {K L : Type u} [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L]
    [Algebra A L] [IsFractionRing A L] [IsScalarTower R A L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem etale_of_field_trace [Module.Finite R A] [IsNoetherianRing R]
    [Module.Projective R (A →ₗ[R] R)] {T : A →ₗ[R] R} (hT : Bijective (pair T))
    (he : ∀ a, algebraMap R K (T a) = Algebra.trace K L (algebraMap A L a)) :
    Module.Projective R A ∧ Algebra.Etale R A := by
  let F := AlgebraicClosure K
  let f (σ : L →ₐ[K] F) : A →ₐ[R] F :=
    (σ.restrictScalars R).comp (IsScalarTower.toAlgHom R A L)
  have hi : Injective f := by
    intro σ τ h
    have h' : σ.toRingHom = τ.toRingHom := IsFractionRing.ringHom_ext (A := A)
      (fun a => DFunLike.congr_fun h a)
    exact AlgHom.ext (fun x => DFunLike.congr_fun h' x)
  apply etale_of_perfect hT hi
  · intro a b h
    apply IsFractionRing.injective A L
    let σ : L →ₐ[K] F := IsAlgClosed.lift
    exact σ.injective (h σ)
  · intro a
    rw [IsScalarTower.algebraMap_apply R K F, he, trace_eq_sum_embeddings]
    rfl

theorem ArithmeticSurface.etale [Module.Finite R A] [IsNoetherianRing R] [IsDomain R]
    (hR : ArithmeticSurface R) {T : A →ₗ[R] R} (hT : Bijective (pair T))
    (he : ∀ a, algebraMap R K (T a) = Algebra.trace K L (algebraMap A L a)) :
    Module.Projective R A ∧ Algebra.Etale R A := by
  haveI := hR.projective_dual (M := A)
  exact etale_of_field_trace hT he
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.ArithmeticSurface.etale

end


-- PencilIntegralTraces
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
open Module Submodule
open scoped nonZeroDivisors
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L : Type u}
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra A L] [IsScalarTower R A L]
    [IsIntegralClosure A R L]

/-- The trace dual of the integral closure in a finite separable field. -/
def IntegralTraces (R : Type u) [CommRing R] (K L : Type u)
    [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L] (x : L) : Prop :=
  ∀ y : L, IsIntegral R y → Algebra.trace K L (x * y) ∈ (1 : Submodule R K)

/-- A trace-dual bound for all powers implies integrality, even without a free
integral basis. -/
theorem integral_of_power_traces [IsNoetherianRing R] {x : L}
    (h : ∀ n : ℕ, IntegralTraces R K L (x ^ n)) : IsIntegral R x := by
  obtain ⟨s,b,hb⟩ := FiniteDimensional.exists_is_basis_integral R K L
  let D := (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
  have hle : (Algebra.adjoin R {x}).toSubmodule ≤ Submodule.span R (Set.range D) := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨n,rfl⟩
    unfold D
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis]
    apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr
    intro y hy
    have hi : Submodule.span R (Set.range b) ≤ (integralClosure R L).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact hb i
    exact h n y (hi hy)
  haveI := isNoetherian_span_of_finite R (Set.finite_range D)
  haveI := isNoetherian_of_le hle
  exact IsIntegral.of_mem_of_fg _ (Module.Finite.iff_fg.mp inferInstance) _
    (Algebra.self_mem_adjoin_singleton R x)

theorem IntegralTraces.of_integral [IsIntegrallyClosed R] {x : L} (hx : IsIntegral R x) :
    IntegralTraces R K L x :=
  fun _ hy => Submodule.mem_one.mpr (IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (hx.mul hy)))
end Purity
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
open Module Submodule
open scoped nonZeroDivisors
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L : Type u}
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra A L] [IsScalarTower R A L]
    [IsIntegralClosure A R L]

theorem trace_representative (f : A →ₗ[R] R) :
    ∃ x : L, IntegralTraces R K L x ∧
      ∀ a : A, Algebra.trace K L (x * algebraMap A L a) = algebraMap R K (f a) := by
  haveI := IsIntegralClosure.isLocalization R K L A
  let ι := (IsScalarTower.toAlgHom R A L).toLinearMap
  let j := Algebra.linearMap R K
  let g := IsLocalizedModule.mapExtendScalars R⁰ ι j K f
  obtain ⟨x,hx⟩ := ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective g
  have he (a : A) : Algebra.trace K L (x * algebraMap A L a) = algebraMap R K (f a) := by
    exact (DFunLike.congr_fun hx (ι a)).trans (IsLocalizedModule.map_apply R⁰ ι j f a)
  refine ⟨x, ?_, he⟩
  intro y hy
  obtain ⟨a, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := A)).mp hy
  exact Submodule.mem_one.mpr ⟨f a,(he a).symm⟩

theorem trace_linear [IsIntegrallyClosed R] :
    ∃ T : A →ₗ[R] R, ∀ a : A, algebraMap R K (T a) = Algebra.trace K L (algebraMap A L a) := by
  have ht (a : A) : ∃ r : R, algebraMap R K r = Algebra.trace K L (algebraMap A L a) :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace
      ((IsIntegralClosure.isIntegral_iff (A := A)).mpr ⟨a,rfl⟩))
  choose t he using ht
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ },he⟩
  · intro a b
    apply IsFractionRing.injective R K
    simp only [map_add,he]
  · intro r a
    apply IsFractionRing.injective R K
    change algebraMap R K (t (r • a)) = algebraMap R K (r * t a)
    rw [map_mul, he, he, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem trace_pair_perfect {T : A →ₗ[R] R}
    (he : ∀ a : A, algebraMap R K (T a) = Algebra.trace K L (algebraMap A L a))
    (h : ∀ x : L, IntegralTraces R K L x → IsIntegral R x) : Bijective (pair T) := by
  constructor
  · intro a b hab
    apply IsIntegralClosure.algebraMap_injective A R L
    apply ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).injective
    obtain ⟨s,B,hB⟩ := FiniteDimensional.exists_is_basis_integral R K L
    apply B.ext
    intro i
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := A)).mp (hB i)
    change Algebra.trace K L (algebraMap A L a * B i) =
      Algebra.trace K L (algebraMap A L b * B i)
    rw [← hy, ← map_mul, ← map_mul, ← he, ← he]
    exact congrArg _ (DFunLike.congr_fun hab y)
  · intro f
    obtain ⟨x,hx,hf⟩ := trace_representative (K := K) (L := L) f
    obtain ⟨a,rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := A)).mp (h x hx)
    refine ⟨a, LinearMap.ext fun b => IsFractionRing.injective R K ?_⟩
    rw [pair_apply, he, map_mul, hf]
end Purity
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
open Module Submodule
open scoped nonZeroDivisors
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L : Type u}
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra A L] [IsScalarTower R A L]
    [IsIntegralClosure A R L]

include R K in
theorem normalization_fraction [IsDomain A] : IsFractionRing A L := by
  haveI := IsIntegralClosure.isLocalization R K L A
  apply IsLocalization.of_le (Algebra.algebraMapSubmonoid A R⁰)
  · rintro _ ⟨x,hx,rfl⟩
    haveI : NoZeroSMulDivisors R L := NoZeroSMulDivisors.trans_faithfulSMul R K L
    haveI : NoZeroSMulDivisors R A := IsIntegralClosure.noZeroSMulDivisors R L
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr
      (nonZeroDivisors.ne_zero hx))
  · intro x hx
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (IsIntegralClosure.algebraMap_injective A R L)).mpr (nonZeroDivisors.ne_zero hx))

theorem ArithmeticSurface.etale_normalization [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hR : ArithmeticSurface R)
    (h : ∀ x, IntegralTraces R K L x → IsIntegral R x) :
    Module.Finite R A ∧ Module.Projective R A ∧ Algebra.Etale R A := by
  haveI : IsDomain A :=
    (IsIntegralClosure.equiv R A L (integralClosure R L)).toMulEquiv.isDomain (integralClosure R L)
  haveI := normalization_fraction (R := R) (A := A) (K := K) (L := L)
  haveI := IsIntegralClosure.finite R K L A
  obtain ⟨T,hT⟩ := trace_linear (R := R) (A := A) (K := K) (L := L)
  exact ⟨inferInstance, hR.etale (trace_pair_perfect hT h) hT⟩
end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

variable [IsDomain A]

theorem normal_at_of_coefficient (P : Ideal A[X]) [P.IsPrime]
    (M : Submonoid A) (V : Type v) [CommRing V] [IsDomain V] [Algebra A V]
    [IsLocalization M V] [IsPrincipalIdealRing V]
    (hle : M.map C ≤ P.primeCompl) : IsIntegrallyClosed (Localization.AtPrime P) := by
  let S := Localization.AtPrime P
  have hum : ∀ a : M.map C, IsUnit (algebraMap A[X] S a) :=
    fun a => IsLocalization.map_units S (⟨a,hle a.2⟩ : P.primeCompl)
  letI := (mapRingHom (algebraMap A V)).toAlgebra
  haveI := Polynomial.isLocalization M V
  let i : V[X] →+* S := IsLocalization.lift hum
  letI : Algebra V[X] S := i.toAlgebra
  haveI : IsScalarTower A[X] V[X] S :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq (S := V[X]) hum a).symm
  haveI := IsLocalization.isLocalization_of_submonoid_le V[X] S _ _ hle
  apply isIntegrallyClosed_of_isLocalization S (P.primeCompl.map (algebraMap A[X] V[X]))
  rintro _ ⟨a,ha,rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  have hu := IsLocalization.map_units S (⟨a,ha⟩ : P.primeCompl)
  change IsUnit (algebraMap A[X] S a) at hu
  rw [IsScalarTower.algebraMap_apply A[X] V[X] S, h0, map_zero] at hu
  exact not_isUnit_zero hu

theorem normal_polynomial (A : Type u) [CommRing A] [IsDomain A] [IsDedekindDomain A] :
    IsIntegrallyClosed A[X] := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ _
  let v := P.comap C
  by_cases hv : v = ⊥
  · apply normal_at_of_coefficient P A⁰ (FractionRing A)
    rintro _ ⟨a,ha,rfl⟩ h
    have h' : a ∈ v := h
    rw [hv] at h'
    exact nonZeroDivisors.ne_zero ha h'
  · haveI : v.IsPrime := Ideal.comap_isPrime _ _
    haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hv
      (Localization.AtPrime v)
    apply normal_at_of_coefficient P v.primeCompl (Localization.AtPrime v)
    rintro _ ⟨a,ha,rfl⟩
    exact ha

theorem normal_open [IsDedekindDomain A] {d : A[X]} (hd : d ≠ 0)
    [Algebra A[X] B] [IsLocalization.Away d B] : IsIntegrallyClosed B := by
  haveI := normal_polynomial A
  exact isIntegrallyClosed_of_isLocalization B (Submonoid.powers d)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.integral_of_power_traces
#print axioms BUFM.PoleProof.Purity.ArithmeticSurface.etale_normalization
#print axioms BUFM.PoleProof.Purity.normal_open

end


-- PencilPurityResult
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

theorem prime_power_cancel [IsDomain B] {t c q b : B} (ht : Prime t)
    (hp : ∃ n : ℕ, c ∣ t ^ n) (hn : ¬ t ∣ q) (h : c ∣ q * b) : c ∣ b := by
  obtain ⟨n,k,hk⟩ := hp
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact pow_ne_zero n ht.ne_zero hk
  apply (mul_dvd_mul_iff_right hk0).mp
  rw [← hk]
  apply ht.pow_dvd_of_dvd_mul_left n hn
  rw [hk, ← mul_assoc]
  exact mul_dvd_mul h (dvd_refl k)

variable [IsDomain A] [IsDedekindDomain A] [IsDomain B]

/-- At any point on the open arithmetic line, a vertical denominator can
be cancelled against the image of a polynomial nonzero on the generic point
of the closed fibre. -/
theorem Fractional.cancel_constant [IsLocalRing B] {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) {d : A[X]} (hd0 : IsUnit (f d)) (c : A) (hc : c ≠ 0) (b : B)
    (h : ∀ v : Ideal A, v.IsMaximal → c ∈ v →
      d.map (Ideal.Quotient.mk v) ≠ 0 →
      ∃ q : A[X], q.map (Ideal.Quotient.mk v) ≠ 0 ∧ f (C c) ∣ f q * b) :
    f (C c) ∣ b := by
  by_cases hu : IsUnit (f (C c))
  · exact hu.dvd
  let v := (maximalIdeal B).comap (f.comp C)
  have hv : c ∈ v := hu
  have hv0 : v ≠ ⊥ := by
    intro hbot
    rw [hbot] at hv
    exact hc hv
  have hv' : v.IsPrime := Ideal.comap_isPrime _ _
  haveI : v.IsMaximal := hv'.isMaximal hv0
  obtain ⟨a,ha,hva,hd,hpow⟩ := constant_power_parameter (f := f.comp C) (hi.comp C_injective)
    v hv0 rfl
  obtain ⟨ht,hiff⟩ := hf.vertical_prime hi v ha hva hva hd
  obtain ⟨q,hq,hqb⟩ := h v inferInstance hv 
    (fun hz => ht.not_unit (isUnit_of_dvd_unit ((hiff d).mpr hz) hd0))
  exact prime_power_cancel ht (hpow c hc) (fun e => hq ((hiff q).mp e)) hqb
end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

variable [IsDomain A] [IsDedekindDomain A] [IsDomain B]

theorem Fractional.open_cancel {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) {d : A[X]}
    (hd : IsUnit (f d)) (c : A) (hc : c ≠ 0) (b : B)
    (h : ∀ v : Ideal A, v.IsMaximal → c ∈ v →
      d.map (Ideal.Quotient.mk v) ≠ 0 →
      ∃ q : A[X], q.map (Ideal.Quotient.mk v) ≠ 0 ∧ f (C c) ∣ f q * b) :
    f (C c) ∣ b := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro P _
  let g := algebraMap B (Localization.AtPrime P)
  have hg : Fractional g := Fractional.localization P.primeCompl
  have hgi : Injective g := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  apply (hg.comp hf).cancel_constant (hgi.comp hi) (d := d) (hd.map g) c hc
  intro v hv hcv hdv
  obtain ⟨q,hq,hqb⟩ := h v hv hcv hdv
  refine ⟨q,hq,?_⟩
  simpa only [map_mul] using (_root_.map_dvd g hqb)

theorem Fractional.open_intersection {K : Type w} [Field K] [Algebra B K]
    [IsFractionRing B K] {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) {d : A[X]}
    (hd : IsUnit (f d)) (z : K)
    (hc : ∃ c, c ≠ 0 ∧ algebraMap B K (f (C c)) * z ∈ (1 : Submodule B K))
    (hv : ∀ v : Ideal A, v.IsMaximal → d.map (Ideal.Quotient.mk v) ≠ 0 →
      ∃ q : A[X], q.map (Ideal.Quotient.mk v) ≠ 0 ∧
        algebraMap B K (f q) * z ∈ (1 : Submodule B K)) :
    z ∈ (1 : Submodule B K) := by
  obtain ⟨c,hc,he⟩ := hc
  obtain ⟨b,hb⟩ := Submodule.mem_one.mp he
  have hdiv : f (C c) ∣ b := by
    apply hf.open_cancel hi hd c hc
    intro v h _ hdv
    obtain ⟨q,hq,hq'⟩ := hv v h hdv
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp hq'
    refine ⟨q,hq,r,IsFractionRing.injective B K ?_⟩
    rw [map_mul, map_mul, hb, hr, mul_left_comm]
  obtain ⟨b', hb'⟩ := hdiv
  apply Submodule.mem_one.mpr
  refine ⟨b',?_⟩
  have hn : algebraMap B K (f (C c)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      ((map_ne_zero_iff _ hi).mpr ((map_ne_zero_iff _ C_injective).mpr hc))
  apply mul_left_cancel₀ hn
  rw [← map_mul, ← hb', hb]
end Purity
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
open Module Submodule IsLocalRing Polynomial
open scoped nonZeroDivisors
namespace Purity
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

variable [IsDomain A] [IsDedekindDomain A] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B]
    {K L : Type v} [Field K] [Field L] [Algebra B K] [IsFractionRing B K] [Algebra B L]
    [Algebra K L] [IsScalarTower B K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem multiple_trace {x y : L} {b : B} (h : IsIntegral B (algebraMap B L b * x))
    (hy : IsIntegral B y) (n : ℕ) :
    algebraMap B K (b ^ n) * Algebra.trace K L (x ^ n * y) ∈ (1 : Submodule B K) := by
  have h' := (IntegralTraces.of_integral (K := K) (h.pow n)) y hy
  rw [mul_pow, mul_assoc, ← map_pow, IsScalarTower.algebraMap_apply B K L,
    ← Algebra.smul_def, map_smul, smul_eq_mul] at h'
  exact h'

include K in
theorem Fractional.open_integral {f : A[X] →+* B}
    (hf : Fractional f) (hi : Injective f) {d : A[X]}
    (hd : IsUnit (f d)) (x : L)
    (hc : ∃ c, c ≠ 0 ∧ IsIntegral B (algebraMap B L (f (C c)) * x))
    (hv : ∀ v : Ideal A, v.IsMaximal → d.map (Ideal.Quotient.mk v) ≠ 0 →
      ∃ q : A[X], q.map (Ideal.Quotient.mk v) ≠ 0 ∧
        IsIntegral B (algebraMap B L (f q) * x)) :
    IsIntegral B x := by
  apply integral_of_power_traces (K := K)
  intro n y hy
  apply hf.open_intersection hi hd
  · obtain ⟨c,hc,h⟩ := hc
    refine ⟨c ^ n, pow_ne_zero n hc, ?_⟩
    rw [map_pow, map_pow]
    exact multiple_trace h hy n
  · intro v h hm
    obtain ⟨q,hq,hq'⟩ := hv v h hm
    refine ⟨q ^ n, ?_, ?_⟩
    · rw [Polynomial.map_pow]
      exact pow_ne_zero n hq
    · rw [map_pow]
      exact multiple_trace hq' hy n
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]

/-- Restrict a field embedding to integral closures. -/
def integralEmbedding (R : Type u) [CommRing R] [Algebra R K] [Algebra R L] [Algebra R E]
    [IsScalarTower R K L] [IsScalarTower R K E] (σ : L →ₐ[K] E) :
    integralClosure R L →+* integralClosure R E where
  toFun := fun a => ⟨σ a, IsIntegral.map σ a.2⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_one' := Subtype.ext (map_one σ)
  map_add' := fun _ _ => Subtype.ext (map_add σ _ _)
  map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)

def Separated (R K L : Type u) [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] (P : Ideal (integralClosure R E)) : Prop :=
  Injective fun σ : L →ₐ[K] E => (Ideal.Quotient.mk P).comp (integralEmbedding R σ)

theorem Separated.element {P : Ideal (integralClosure R E)} (h : Separated R K L P)
    {σ τ : L →ₐ[K] E} (hστ : σ ≠ τ) :
    ∃ a : integralClosure R L, integralEmbedding R σ a - integralEmbedding R τ a ∉ P := by
  by_contra! hh
  apply hστ
  apply h
  exact RingHom.ext fun a => Ideal.Quotient.eq.mpr (hh a)

theorem IntegralTraces.weighted {x : L} (hx : IntegralTraces R K L x) {P : Ideal (integralClosure R E)}
    (hP : P.IsPrime) (hs : Separated R K L P) (σ : L →ₐ[K] E)
    (U : Finset (L →ₐ[K] E)) (hu : σ ∉ U) :
    ∃ w : (L →ₐ[K] E) → integralClosure R E, w σ ∉ P ∧ (∀ τ ∈ U, w τ = 0) ∧
      ∀ a : integralClosure R L, IsIntegral R (∑ τ, (w τ : E) * τ (x * a)) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp, ?_⟩
    intro a
    simp only [OneMemClass.coe_one, one_mul, ← trace_eq_sum_embeddings]
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp (hx a a.2)
    rw [← hr, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  | @insert ρ U _ ih =>
    obtain ⟨w,hw,hz,hm⟩ := ih (fun h => hu (Finset.mem_insert_of_mem h))
    obtain ⟨a,ha⟩ := hs.element (σ := σ) (τ := ρ) (fun h => hu (by simp [h]))
    refine ⟨fun τ => w τ * (integralEmbedding R τ a - integralEmbedding R ρ a), ?_, ?_, ?_⟩
    · exact fun h => (hP.mem_or_mem h).elim hw ha
    · intro τ hτ
      dsimp only
      rcases Finset.mem_insert.mp hτ with rfl | h
      · rw [sub_self, mul_zero]
      · rw [hz _ h, zero_mul]
    · intro b
      have e := (hm (a*b)).sub ((show IsIntegral R (ρ a) from (integralEmbedding R ρ a).2).mul (hm b))
      convert e using 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      change (w τ : E) * (τ a - ρ a) * τ (x * b) =
        (w τ : E) * τ (x * ((a : L) * b)) - ρ a * ((w τ : E) * τ (x * b))
      simp only [map_mul]
      ring
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]

def denominatorIdeal (R : Type u) [CommRing R] [Algebra R E] (z : E) :
    Ideal (integralClosure R E) where
  carrier := {a | IsIntegral R ((a : E) * z)}
  zero_mem' := by simpa using (isIntegral_zero : IsIntegral R (0 : E))
  add_mem' := by
    intro a b ha hb
    change IsIntegral R ((↑(a+b) : E) * z)
    rw [Subalgebra.coe_add, add_mul]
    exact IsIntegral.add ha hb
  smul_mem' := by
    intro a b hb
    change IsIntegral R (((a : E) * (b : E)) * z)
    rw [mul_assoc]
    exact IsIntegral.mul a.2 hb

theorem IntegralTraces.not_le {x : L} (hx : IntegralTraces R K L x)
    {P : Ideal (integralClosure R E)} (hP : P.IsPrime) (hs : Separated R K L P)
    (σ : L →ₐ[K] E) : ¬denominatorIdeal R (σ x) ≤ P := by
  obtain ⟨w,hw,hz,hm⟩ := hx.weighted hP hs σ (Finset.univ.erase σ) (by simp)
  intro h
  apply hw
  apply h
  have he := hm 1
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) ?_] at he
  · rw [OneMemClass.coe_one, mul_one] at he
    exact he
  · intro τ ht hτ
    rw [hz τ (Finset.mem_erase.mpr ⟨hτ,ht⟩), ZeroMemClass.coe_zero, zero_mul]

theorem IntegralTraces.avoid {x : L} (hx : IntegralTraces R K L x)
    (M : Submonoid R) (hs : ∀ P : Ideal (integralClosure R E), P.IsPrime →
      (∀ m ∈ M, algebraMap R (integralClosure R E) m ∉ P) → Separated R K L P) :
    ∃ m ∈ M, IsIntegral R (algebraMap R L m * x) := by
  let σ : L →ₐ[K] E := IsAlgClosed.lift
  let D := denominatorIdeal R (σ x)
  let S := M.map (algebraMap R (integralClosure R E))
  have h : ¬Disjoint (D : Set (integralClosure R E)) S := by
    intro h
    obtain ⟨P,hP,hD,hS⟩ := D.exists_le_prime_disjoint S h
    apply hx.not_le hP (hs P hP ?_) σ hD
    exact fun m hm h => Set.disjoint_left.mp hS h ⟨m,hm,rfl⟩
  obtain ⟨_,hd,m,hm,rfl⟩ := Set.not_disjoint_iff.mp h
  refine ⟨m,hm,(isIntegral_algHom_iff (σ.restrictScalars R) σ.injective).mp ?_⟩
  rw [map_mul, AlgHom.commutes]
  exact hd
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
open Polynomial
open scoped nonZeroDivisors
variable {O : Type u} [CommRing O] [IsDomain O] [IsDedekindDomain O]

/-- The horizontal fibre or the generic point of a vertical fibre. -/
def CodimensionTest {S : Type u} [CommRing S] (f : O[X] →+* S) (P : Ideal S) : Prop :=
  (∀ c : O, c ≠ 0 → f (C c) ∉ P) ∨
  ∃ v : Ideal O, v.IsMaximal ∧ ∀ q, f q ∈ P ↔ q.map (Ideal.Quotient.mk v) = 0

theorem codimension_of_vertical_avoid {S : Type u} [CommRing S]
    (f : O[X] →+* S) {P : Ideal S} (hP : P.IsPrime) {v : Ideal O} (hv : v.IsMaximal)
    (h : ∀ q, q.map (Ideal.Quotient.mk v) ≠ 0 → f q ∉ P) : CodimensionTest f P := by
  by_cases hh : ∀ c : O, c ≠ 0 → f (C c) ∉ P
  · exact Or.inl hh
  push_neg at hh
  obtain ⟨c,hc,hc'⟩ := hh
  let w := P.comap (f.comp C)
  have hw0 : w ≠ ⊥ := w.ne_bot_iff.mpr ⟨c,hc',hc⟩
  have hw : w.IsMaximal := (Ideal.comap_isPrime _ _).isMaximal hw0
  have hwv : w = v := by
    apply hw.eq_of_le hv.ne_top
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    by_contra h0
    exact h (C x) (by rw [map_C]; exact (map_ne_zero_iff _ C_injective).mpr h0) hx
  refine Or.inr ⟨v,hv,fun q => ⟨fun hq => by_contra fun hn => h q hn hq, ?_⟩⟩
  intro hq
  rw [q.as_sum_range_C_mul_X_pow, _root_.map_sum]
  apply P.sum_mem
  intro i _
  rw [map_mul]
  apply P.mul_mem_right
  change q.coeff i ∈ w
  rw [hwv, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hq, coeff_zero]

def UnramifiedTest (f : O[X] →+* R) (K L E : Type u) [Field K] [Field L] [Field E]
    [Algebra R K] [Algebra R L] [Algebra R E] [Algebra K L] [Algebra K E]
    [IsScalarTower R K L] [IsScalarTower R K E] : Prop :=
  ∀ (P : Ideal (integralClosure R E)), P.IsPrime →
    CodimensionTest ((algebraMap R (integralClosure R E)).comp f) P → Separated R K L P

theorem UnramifiedTest.constant {f : O[X] →+* R} (h : UnramifiedTest f K L E)
    {x : L} (hx : IntegralTraces R K L x) :
    ∃ c, c ≠ 0 ∧ IsIntegral R (algebraMap R L (f (C c)) * x) := by
  have he := hx.avoid (E := E) (O⁰.map (f.comp C)) fun P hP hm =>
    h P hP (Or.inl fun c hc => hm (f (C c)) ⟨c,mem_nonZeroDivisors_of_ne_zero hc,rfl⟩)
  obtain ⟨_,⟨c,hc,rfl⟩,hi⟩ := he
  exact ⟨c,nonZeroDivisors.ne_zero hc,hi⟩

theorem UnramifiedTest.vertical {f : O[X] →+* R} (h : UnramifiedTest f K L E)
    {x : L} (hx : IntegralTraces R K L x) (v : Ideal O) (hv : v.IsMaximal) :
    ∃ q : O[X], q.map (Ideal.Quotient.mk v) ≠ 0 ∧
      IsIntegral R (algebraMap R L (f q) * x) := by
  let m := (O ⧸ v)[X]⁰.comap (mapRingHom (Ideal.Quotient.mk v))
  have he := hx.avoid (E := E) (m.map f) fun P hP hm =>
    h P hP (codimension_of_vertical_avoid _ hP hv fun q hq =>
      hm (f q) ⟨q,mem_nonZeroDivisors_of_ne_zero hq,rfl⟩)
  obtain ⟨_,⟨q,hq,rfl⟩,hi⟩ := he
  exact ⟨q,nonZeroDivisors.ne_zero hq,hi⟩
end Purity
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
open Module Submodule
namespace Purity
variable {R : Type u} [CommRing R] [IsDomain R] {K L E : Type u}
    [Field K] [Field L] [Field E] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsAlgClosed E]
open Polynomial
open scoped nonZeroDivisors
variable {O : Type u} [CommRing O] [IsDomain O] [IsDedekindDomain O]

/-- Purity on any open arithmetic line over a Dedekind domain, tested only
through reductions of the field embeddings above characteristic zero and
at the generic points of the residue fibres. -/
theorem UnramifiedTest.purity [Algebra O[X] R] {d : O[X]} [IsLocalization.Away d R]
    (hd : d ≠ 0) (h : UnramifiedTest (algebraMap O[X] R) K L E)
    (D : Type u) [CommRing D] [Algebra R D] [Algebra D L] [IsScalarTower R D L]
    [IsIntegralClosure D R L] :
    Module.Finite R D ∧ Module.Projective R D ∧ Algebra.Etale R D := by
  haveI := normal_open (B := R) hd
  haveI := IsLocalization.isNoetherianRing (Submonoid.powers d) R inferInstance
  apply (open_surface (B := R) d hd).etale_normalization (K := K) (L := L)
  intro x hx
  apply (Fractional.localization (B := R) (Submonoid.powers d)).open_integral
    (K := K) (IsLocalization.injective R (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero hd))) (IsLocalization.Away.algebraMap_isUnit d) x
    (h.constant hx)
  exact fun v hv _ => h.vertical hx v hv

theorem UnramifiedTest.finite_etale [Algebra O[X] R] {d : O[X]} [IsLocalization.Away d R]
    (hd : d ≠ 0) (h : UnramifiedTest (algebraMap O[X] R) K L E) :
    Module.Finite R (integralClosure R L) ∧ Module.Flat R (integralClosure R L) ∧
      Algebra.Etale R (integralClosure R L) := by
  obtain ⟨hfin,hproj,het⟩ := h.purity hd (integralClosure R L)
  exact ⟨hfin,inferInstance,het⟩
end Purity
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.UnramifiedTest.purity
#print axioms BUFM.PoleProof.Purity.UnramifiedTest.finite_etale

end
