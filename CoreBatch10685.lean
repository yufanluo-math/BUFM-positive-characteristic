import CoreBatch10680
import CoreBatch10678
import CoreBatch10653
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.FinCases
import CoreBatch10613
import RedSGradedFibre
import CoreBatch10670
import CoreBatch10649


-- RedPGerm
section



/-! # Galois local points of a plane curve at primes of good reduction -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

open BUFM.Geometry.EtaleConstruction Reduction.FiniteDVR

namespace Constants
variable [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [Algebra R K] [IsFractionRing R K] [Finite F] [Algebra (ResidueField R) F]

open Plane
variable {S : Type u} [CommRing S]

theorem germ (a : S →+* R) {f : S[X][X]} (hm : f.Monic) (δ : S[X])
    (hg : Irreducible (change (algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)))
      (change ((residue R).comp a) f)))
    (hd : derivative (change ((residue R).comp a) f) ≠ 0)
    (hδ : δ.map ((residue R).comp a) ≠ 0) {n : ℕ} (hn : 1 < n) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (s t : L), ¬ n ∣ finrank K L ∧
      atPt ((algebraMap K L).comp ((algebraMap R K).comp a)) s t f = 0 ∧
      δ.eval₂ ((algebraMap K L).comp ((algebraMap R K).comp a)) s ≠ 0 := by
  obtain ⟨E,l,b,r,x,y,h,d,t,c⟩ := has_point (hm.map _) hg hd hδ hn
  let p := (algebraMap (ResidueField R) E).comp (residue R)
  have h' : atPt p x y (change a f) = 0 := by
    rw [at_change]
    rw [at_change] at h
    exact h
  have d' : atPt p x y (derivative (change a f)) ≠ 0 := by
    rw [change,derivative_map]
    rw [derivative_map] at d
    rw [show _ = _ from at_change a p x y (derivative f)]
    rw [show _ = _ from at_change ((residue R).comp a) (algebraMap (ResidueField R) E) x y (derivative f)] at d
    exact d
  have t' : (δ.map a).eval₂ p x ≠ 0 := by
    rw [eval₂_map]
    rw [eval₂_map] at t
    exact t
  obtain ⟨L,m,u,v,w,s,z,hy,hf,he⟩ := plane (K:=K) _ (hm.map _) _ x y h' d' t'
  let i := (algebraMap K L).comp (algebraMap R K)
  have hf' : atPt i s z (change a f) = 0 := hf
  rw [at_change] at hf'
  rw [eval₂_map] at he
  exact ⟨L,m,u,v,w,s,z,by rw [hy]; exact c,hf',he⟩

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedSBasis
section




/-! # The graded integral model admits a homogeneous basis -/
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

structure Axis (x : R) : Prop where
  ne : x≠0
  small : x ∈ maximalIdeal R
  cmp : Comparable (Closed x)

omit [IsNoetherianRing R] in
theorem Cover.homogeneous_basis (h : Cover x V) (hx : Axis x) (d : ℕ) [NeZero d]
    [Module.Finite (Root d x) (Lat d x V)] [IsNoetherianRing (Root d x)] :
    ∃ (I : Type u) (_ : Fintype I) (b : Basis I (Root d x) (Lat d x V))
      (g : I → ZMod d), ∀ i, Pure (g i) (b i).val := by
  haveI := root_local d hx.small
  have hD : Depth (reduce d x) (rad d x) (Lat d x V) :=
    { surj := reduce_surj d x
      ker := reduce_zero
      cmp := hx.cmp
      regular := h.lat_inj d
      sat := h.lat_sat }
  obtain ⟨s,hs,hs'⟩ := homogeneous_generators d x V
  obtain ⟨I,_,b,hb⟩ := hD.extract s hs
  choose g hg using fun i ↦ hs' _ (hb i)
  exact ⟨I,inferInstance,b,g,hg⟩

theorem Cover.basis (h : Cover x V) (hx : Axis x) (d : ℕ) [NeZero d] :
    ∃ (I : Type u) (_ : Fintype I) (b : Basis I (Root d x) (Lat d x V))
      (g : I → ZMod d), ∀ i, Pure (g i) (b i).val := by
  haveI := h.lat_finite d
  exact h.homogeneous_basis hx d

#print axioms Cover.basis

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSAxis
section




/-! # Two generators of the maximal ideal yield the required valuation quotient -/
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

theorem axis_of_pair (hx : x ≠ 0) (y : Fin 2 → R) (hy : y 0 = x)
    (hm : maximalIdeal R = Ideal.span (Set.range y)) : Axis x := by
  let J := Ideal.span ({x}:Set R)
  have hs : x ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span ⟨0,hy⟩
  haveI : IsLocalRing (Closed x) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk J) = maximalIdeal (Closed x) := by
    ext z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    simp [sup_eq_left.mpr (le_maximalIdeal (show J ≠ ⊤ from hp.ne_top))]
    exact not_iff_not.mpr (isUnit_map_iff (Ideal.Quotient.mk J) a).symm
  refine ⟨hx,hs,comparable_principal ?_⟩
  refine ⟨Ideal.Quotient.mk J (y 1),?_⟩
  rw [← hmap,hm,Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    fin_cases i
    · change Ideal.Quotient.mk J (y 0) ∈ _
      rw [hy,Ideal.Quotient.eq_zero_iff_mem.mpr
        (show x ∈ J from Ideal.subset_span rfl)]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨_,⟨1,rfl⟩,rfl⟩

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] hp in
theorem nonzero_open {S : Type u} [CommRing S] [Algebra R S] [IsLocalization.Away x S]
    (V : Type u) [CommRing V] [Nontrivial V] [Algebra S V] : x≠0 := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S:=S) x).map (algebraMap S V)
  intro he
  rw [he,map_zero,map_zero] at h
  exact h.ne_zero rfl

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSDownMap
section



/-! # Multiplication structure constants descend with the homogeneous basis -/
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
variable {e q : ℕ} [NeZero e] [NeZero q]

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
    {g : I → ZMod d} {c : I → Lat e x V}

theorem grow_repr (h : d=e*q) (b' : Basis I (Root e x) (Lat e x V))
    (hc : ∀ i, grow h x V (b' i) = b i) (a : Lat e x V) (i : I) :
    magnify h x (b'.repr a i) = b.repr (grow h x V a) i := by
  have he := congrArg (grow h x V) (b'.sum_repr a)
  simp only [map_sum,grow_smul,hc] at he
  rw [← he]
  simp [map_sum,Finsupp.finset_sum_apply,Basis.repr_self,Finsupp.single_apply]

theorem grow_mapped (h : d=e*q) (b' : Basis I (Root e x) (Lat e x V))
    (hc : ∀ i, grow h x V (b' i) = b i) : Mapped b' b (magnify h x).toRingHom := by
  intro i j k
  change magnify h x _ = _
  rw [grow_repr h b' hc,map_mul,hc,hc]

theorem Coordinated.descend (hb : Coordinated b g)
    (h : d=e*q) (hq : ∀ i, q ∣ (g i).val) :
    ∃ b' : Basis I (Root e x) (Lat e x V), Mapped b' b (magnify h x).toRingHom := by
  choose c hc using fun i ↦ grow_preimage (a:=b i) h (hb i) (hq i)
  let b' := Basis.mk (independent_down h hc) (hb.span h hc hq)
  exact ⟨b',grow_mapped h b' (fun i ↦ by rw [show b' i = c i from Basis.mk_apply _ _ _]; exact hc i)⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSTame
section





/-! # Removing the entire residue-characteristic part of the Kummer index -/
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
variable {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

open IsLocalRing

theorem Coordinated.tame_support (hb : Coordinated b g) (hx : x ∈ maximalIdeal R)
    (hu : IsUnit (gram b).det) :
    ∃ e q : ℕ, d=e*q ∧ (e:ResidueField R) ≠ 0 ∧ ∀ i, q ∣ (g i).val := by
  letI := (closedPoint d hx).toAlgebra
  have hgr : Graded (b.baseChange (ResidueField R)) g :=
    hb.graded (closedPoint_rad _ hx)
  have hm : IsUnit (gram (b.baseChange (ResidueField R))).det := by
    rw [← gram_base]
    exact hu.map _
  exact index_of_orders (ResidueField R) g (hgr.nonzero_order hm)

theorem Coordinated.tame (hb : Coordinated b g) (hx : x ∈ maximalIdeal R)
    (hu : IsUnit (gram b).det) :
    ∃ (e : ℕ) (_ : NeZero e) (b' : Basis I (Root e x) (Lat e x V)),
      (e:ResidueField R) ≠ 0 ∧ IsUnit (gram b').det := by
  obtain ⟨e,q,h,he,hq⟩ := hb.tame_support hx hu
  haveI : NeZero e := ⟨fun h0 ↦ he (by rw [h0,Nat.cast_zero])⟩
  haveI : NeZero q := ⟨fun h0 ↦ (NeZero.ne d) (by rw [h,h0,mul_zero])⟩
  obtain ⟨b',hm⟩ := hb.descend h hq
  refine ⟨e,inferInstance,b',he,(magnify_unit hx h _).mp ?_⟩
  change IsUnit ((magnify h x).toRingHom (gram b').det)
  rw [hm.gram]
  exact hu

#print axioms Coordinated.tame

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPuncture
section


/-! # The comparison over the canonical localized rings -/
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

open scoped TensorProduct
variable {S : Type u} [CommRing S] [Algebra R S] [Algebra S V] [IsScalarTower R S V]
    [IsLocalization.Away x S]

abbrev Puncture (d : ℕ) (x : R) :=
  Localization.Away (algebraMap R (Root d x) x)

def fromRing (d : ℕ) (x : R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away x S] : S →+* Puncture d x :=
  IsLocalization.Away.lift x
    (g:=(algebraMap (Root d x) (Puncture d x)).comp (algebraMap R (Root d x)))
    (IsLocalization.Away.algebraMap_isUnit (S:=Puncture d x) (algebraMap R (Root d x) x))

theorem Cover.open_nontrivial (h : Cover x V) (d : ℕ) [NeZero d] :
    Nontrivial (Puncture d x) := by
  haveI := root_nontrivial d (algebraMap R V x)
  have hu : IsUnit (algebraMap (Root d x) (Ext d x V) (algebraMap R (Root d x) x)) := by
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R V (Ext d x V)]
    exact h.unit.map _
  let φ : Puncture d x →+* Ext d x V := IsLocalization.Away.lift _ hu
  exact ⟨0,1,fun e ↦ zero_ne_one (by simpa using congrArg φ e : (0:Ext d x V) = 1)⟩

include S in
theorem Cover.standard (h : Cover x V) (d : ℕ) [NeZero d] :
    letI := (fromRing d x S).toAlgebra
    Nonempty ((Puncture d x ⊗[S] V) ≃ₐ[Puncture d x]
      (Puncture d x ⊗[Root d x] Lat d x V)) := by
  let T := Root d x
  let U := Puncture d x
  haveI : IsScalarTower R T U := inferInstance
  letI := (fromRing d x S).toAlgebra
  haveI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp
    (S:=S) x (g:=(algebraMap T U).comp (algebraMap R T))
    (IsLocalization.Away.algebraMap_isUnit (S:=U) (algebraMap R T x))).symm
  exact h.comparison (d:=d) (S:=S) (U:=U)

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedGProductDimension
section


/-! # The dimension of the completed tensor product over a DVR -/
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

open Series MvPowerSeries

theorem dimension [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K]
    (sr : SameResidue (algebraMap O R)) (sk : SameResidue (algebraMap O K))
    (fr : Module.Flat O R) (fk : Module.Flat O K) {d e : ℕ}
    (hd : ringKrullDim R = ↑(d+1)) (he : ringKrullDim K = ↑(e+1)) :
    ringKrullDim (Completed O R K) = ↑(d+e+1) := by
  obtain ⟨nr,cr,lr,_,_⟩ := sr
  obtain ⟨nk,ck,lk,_,bk⟩ := sk
  haveI : Finite (ResidueField K) := Finite.of_surjective _ bk
  let σ := ULift.{u} (Fin e)
  let v : Fin e ≃ σ := Equiv.ulift.symm
  obtain ⟨g,hc,hi,hg⟩ := series_over_dvr v fk he
  haveI : IsLocalHom g := toward_finite g
  obtain ⟨B,_,j,i,H,hj⟩ := finite_pushout (MvPowerSeries.map σ (algebraMap O R)) g hg
  obtain ⟨w,hw⟩ := presentation_exists H ordinary hc
  obtain ⟨E,_⟩ := hw.identify hg hj
  rw [ringKrullDim_eq_of_ringEquiv E,finite_pushout_dimension H (injective_of_flat fr) hi hj v hd,
      show d+1+e=d+e+1 by omega]

end BUFM.TameGeometry.TensorCompletion.Direct
end


end
