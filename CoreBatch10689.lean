import CoreBatch10571
import CoreBatch10683
import CoreBatch10680
import CoreBatch10465
import CoreBatch10685
import Mathlib.Data.Nat.Factorial.Basic
import CoreBatch10678


-- RedGCurveReduction
section





/-! # Simultaneous nonvanishing via a truncated valuation ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {k R K A D : Type u} [Field k] [Field A] [CommRing R] [CommRing K]
    [IsLocalRing R] [IsLocalRing K] [Algebra k R] [Algebra k K] [Algebra k A]
    [IsNoetherianRing R] [IsNoetherianRing K] [Finite (ResidueField R)] [Finite (ResidueField K)]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal K) K]

theorem escapes [CommRing D] [IsLocalRing D] [IsHausdorff (maximalIdeal D) D]
    {x : D} (h : x ≠ 0) : ∃ n : ℕ, x ∉ maximalIdeal D ^ n := by
  by_contra! hh
  exact h (Patch.eq_of_precisions _ fun n ↦ by
    rw [map_zero,Ideal.Quotient.eq_zero_iff_mem]
    exact hh n)

omit [IsNoetherianRing R] [Finite (ResidueField R)] [Finite (ResidueField K)] in
theorem truncated_nonvanishing [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [IsAdicComplete (maximalIdeal D) D] [Finite (ResidueField D)]
    (hg : ClosedIntegral k K)
    {x y : Completed k R K ⊗[k] A} (φ ψ : Test k K) (f : R ⊗[k] A →+* D)
    (hf : IsLocalHom (f.comp (firstMap k R A)))
    (hx : f (readTest R A φ x) ≠ 0) (hy : f (readTest R A ψ y) ≠ 0) :
    x * y ≠ 0 := by
  obtain ⟨a,ha⟩ := escapes hx
  obtain ⟨b,hb⟩ := escapes hy
  let n := a + b + 1
  let I := maximalIdeal D ^ n
  let B := D ⧸ I
  letI : Algebra k D := (f.comp (algebraMap k (R ⊗[k] A))).toAlgebra
  haveI : Finite (D ⧸ maximalIdeal D) := inferInstanceAs (Finite (ResidueField D))
  haveI : Finite B := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  haveI : Nontrivial B := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top (Ideal.pow_le_self (Nat.succ_ne_zero _)))
  let q := Ideal.Quotient.mk I
  haveI : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  haveI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  haveI : Module.Finite k B := Module.Finite.of_finite
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  let l : R ⊗[k] A →ₐ[k] B := {q.comp f with commutes' := fun _ ↦ rfl}
  have hl : IsLocalHom (l.toRingHom.comp (firstMap k R A)) :=
    RingHom.isLocalHom_comp q (f.comp (firstMap k R A))
  obtain ⟨g,hg'⟩ := specialize_read (K:=K) l hl
  have h : g x * g y ≠ 0 := truncated_product hg (show 0 < n by unfold n;omega)
    φ.val ψ.val ha hb (by unfold n;omega) (hg' φ x) (hg' ψ y)
  intro he
  exact h (by rw [← map_mul,he,map_zero])

theorem field_closed (hr : ClosedIntegral k R) (hk : ClosedIntegral k K) :
    ClosedIntegral k (Completed k R K) := by
  intro A _ _ _
  have h : Approximable k K := field_approximation
  haveI : Nontrivial (Completed k R K) := h.nontrivial
  haveI : IsDomain (R ⊗[k] A) := hr A
  refine @NoZeroDivisors.to_isDomain _ _ inferInstance ?_
  constructor
  intro x y he
  by_contra! hxy
  obtain ⟨φ,hφ⟩ := h.detect hxy.1
  obtain ⟨ψ,hψ⟩ := h.detect hxy.2
  obtain ⟨_,_,f,hf,hx,hy,_⟩ := pair_curve hφ hψ one_ne_zero
  exact truncated_nonvanishing hk φ ψ f hf hx hy he

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGMixedClosed
section


/-! # The closed-fibre assertion for completion over the original coefficient ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

theorem special {k : Type u} [Field k] [Finite k]
    [IsLocalRing R] [IsLocalRing K] [Algebra O R] [Algebra O K] [Algebra k R] [Algebra k K]
    {π : O →+* k} (hs : Function.Surjective π)
    (hr : algebraMap O R = (algebraMap k R).comp π)
    (hk : algebraMap O K = (algebraMap k K).comp π)
    (sr : SameResidue (algebraMap k R)) (sk : SameResidue (algebraMap k K))
    (gr : ClosedIntegral k R) (gk : ClosedIntegral k K) : MixedClosed O k R K := by
  obtain ⟨nr,cr,lr,_,br⟩ := sr
  obtain ⟨nk,ck,lk,_,bk⟩ := sk
  haveI : Finite (ResidueField k) := Finite.of_surjective _ (residue_surjective (R:=k))
  haveI : Finite (ResidueField R) := Finite.of_surjective _ br
  haveI : Finite (ResidueField K) := Finite.of_surjective _ bk
  obtain ⟨e,he⟩ := completed_quotient hs hr hk
  letI := (residueMap O k R K).toAlgebra
  have g : GeoField (algebraMap k (Completed k R K)) := field_criterion.mpr (field_closed gr gk)
  change ClosedIntegral k (Completed O R K)
  apply field_criterion.mp
  intro L _ _ _
  exact (g L).transport e.symm (fun t ↦ by rw [← he,e.symm_apply_apply];rfl)

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGPublishedProducts
section



/-! # The three completed tensor product results -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000

theorem products : PublishedProducts.{u} where
  dimension := by
    intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sr sk fr fk d e hd he
    exact Direct.dimension sr sk fr fk hd he
  integral := by
    intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sr sk fr fk hr hk
    exact Direct.integral sr sk fr fk hr hk
  special := by
    intro O F R K _ _ _ _ _ _ _ π _ _ _ _ _ _ _ _ _ _ hs hr hk sr sk cr ck
    exact Direct.special hs hr hk sr sk cr ck

#print axioms dimension
#print axioms integral
#print axioms special
#print axioms products

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedSDiscriminant
section




/-! # The discriminant survives reduction modulo the radical parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

variable [hp : (Ideal.span ({x}:Set R)).IsPrime] [CharZero (Generic x)]

theorem Coordinated.generic_gram (hb : Coordinated b g) (h : Cover x V)
    (hd : Divisible (Fintype.card I) d) :
    reduce d x (gram b).det ≠ 0 := by
  letI := (genericPoint d x).toAlgebra
  have hgr : Graded (b.baseChange (Generic x)) g :=
    hb.graded (generic_rad d x)
  have he := hgr.gram_ne_zero (hb.homogeneous_reduced h hd generic_zero (generic_clear d))
  rw [← gram_base] at he
  exact fun hz ↦ he ((generic_zero _).mpr hz)

#print axioms Coordinated.generic_gram

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSFull
section






/-! # Unimodular discriminant after a factorial root substitution -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open IsLocalRing Module
variable {R V : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} [hp : (Ideal.span ({x}:Set R)).IsPrime]
    [CommRing V] [Nontrivial V] [Algebra R V] {d : ℕ} [NeZero d]

open scoped TensorProduct
variable {S : Type u} [CommRing S] [Algebra R S] [Algebra S V] [IsScalarTower R S V]
    [IsLocalization.Away x S] [Algebra.Etale S V] [CharZero (Generic x)]
  {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)} {g : I → ZMod d}

theorem Coordinated.perfect (hb : Coordinated b g) (h : Cover x V)
    (hx : Axis x) {n : ℕ} (f : (Fin n → S) →ₗ[S] V)
    (hf : Function.Surjective f) (hn : Divisible n d) : IsUnit (gram b).det := by
  letI := (fromRing d x S).toAlgebra
  haveI := h.open_nontrivial d
  obtain ⟨e⟩ := h.standard (S:=S) d
  have hr := open_bound b f hf e
  have hd : Divisible (Fintype.card I) d := fun i hi hj ↦ hn i hi (hj.trans hr)
  have hg := hb.generic_gram h hd
  have hu := open_gram b e
  obtain ⟨m,hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
    (algebraMap R (Root d x) x)).mp hu
  rw [← rad_pow,← pow_mul] at hm
  exact unit_from_power hx.ne hg _ hm

include S in
theorem Cover.perfect (h : Cover x V) (hx : Axis x) [Module.Finite S V] :
    ∃ (d : ℕ) (_ : NeZero d) (I : Type u) (_ : Fintype I)
      (b : Basis I (Root d x) (Lat d x V)) (g : I → ZMod d),
      Coordinated b g ∧ IsUnit (gram b).det := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' S V
  let d := Nat.factorial n
  haveI : NeZero d := ⟨(Nat.factorial_pos n).ne'⟩
  obtain ⟨I,_,b,g,hb⟩ := h.basis hx d
  have h₀ : Coordinated b g := hb
  exact ⟨d,inferInstance,I,inferInstance,b,g,h₀,h₀.perfect h hx f hf
    (fun _ hi hj ↦ Nat.dvd_factorial hi hj)⟩

#print axioms Cover.perfect

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSModel
section






/-! # Tamely ramified root extensions over a local surface -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open IsLocalRing
open scoped TensorProduct

theorem root_model {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hpair : ∃ y : Fin 2 → R, y 0 = x ∧ maximalIdeal R = Ideal.span (Set.range y))
    [hp : (Ideal.span ({x}:Set R)).IsPrime] [CharZero (Generic x)]
    (V : Type u) [CommRing V] [Nontrivial V] [Algebra (Localization.Away x) V]
    [Module.Finite (Localization.Away x) V] [Module.Flat (Localization.Away x) V]
    [Algebra.Etale (Localization.Away x) V] :
    ∃ d : ℕ, (d : ResidueField R) ≠ 0 ∧
    letI := (fromRing d x (Localization.Away x)).toAlgebra
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (Root d x) B)
      (_ : Module.Finite (Root d x) B) (_ : Module.Flat (Root d x) B)
      (_ : Algebra.Etale (Root d x) B),
      Nonempty ((Puncture d x ⊗[Localization.Away x] V) ≃ₐ[Puncture d x]
        (Puncture d x ⊗[Root d x] B)) := by
  obtain ⟨y,hy,hm⟩ := hpair
  have hx : x ≠ 0 := nonzero_open (x:=x) (S:=Localization.Away x) V
  have haxis := axis_of_pair hx y hy hm
  let S := Localization.Away x
  letI := ((algebraMap S V).comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S V := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rfl
  have h : Cover x V := cover_of_etale (S:=S) hx
  obtain ⟨d,_,I,_,b,g,hb,hu⟩ := h.perfect (S:=S) haxis
  obtain ⟨e,_,b',he,hu'⟩ := hb.tame haxis.small hu
  haveI : Module.Finite (Root e x) (Lat e x V) := Module.Finite.of_basis b'
  haveI : Module.Free (Root e x) (Lat e x V) := Module.Free.of_basis b'
  haveI : Algebra.Etale (Root e x) (Lat e x V) := etale_of_gram hu'
  exact ⟨e,he,Lat e x V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,h.standard (S:=S) e⟩

#print axioms root_model

end BUFM.PositiveBG.Specialization.Surface
end

end
