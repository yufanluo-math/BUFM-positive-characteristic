import Mathlib.Data.ZMod.Basic
import CoreBatch00464
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import CoreBatch00313
import Mathlib.Algebra.Homology.LocalCohomology
import CoreBatch00327
import CoreBatch00360
import Positive.Goal
import CoreBatch00236
import CoreBatch00366
import CoreBatch00424
import CoreBatch00453


-- Positive.TheLiftsOfOnePunctureInThePowerCover
section




/-! # Transport of the local monodromy at one through the cyclic power cover -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
variable {R k : Type*} [CommRing R] [Field k]
    {W V : Type*} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module k V]
    {n : ℕ}

variable [FiniteDimensional k V]


theorem atOne.transport {T : End k V} (h : atOne T n) (e : V ≃ₗ[k] V) :
    atOne (e.conj T) n := by
  refine ⟨(e.charpoly_conj T).trans h.1,?_⟩
  have hs : (LinearMap.ker (T-1)).map (e : V →ₗ[k] V) ≤ LinearMap.ker (e.conj T - 1) := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ LinearMap.ker (T-1) at hx
    simp only [LinearMap.mem_ker,LinearMap.sub_apply, Module.End.one_apply,sub_eq_zero] at hx ⊢
    change e.conj T (e x) = e x
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply,hx]
  exact h.2.trans ((e.submoduleMap (LinearMap.ker (T-1))).finrank_eq.le.trans
    (Submodule.finrank_mono hs))

/-- A lift of the standard circle at one is obtained by transporting
the circle along the i-th power of the circle about zero. -/
def liftedCircles {m : ℕ} [NeZero m] (T : ZMod m → End k V) (n : ℕ) : Prop :=
  ∃ γ₀ : V ≃ₗ[k] V, ∃ γ₁ : End k V, atOne γ₁ n ∧
    ∀ i, T i = (γ₀ ^ i.val).conj γ₁

theorem liftedCircles.each {m : ℕ} [NeZero m] {T : ZMod m → End k V}
    (h : liftedCircles T n) (i : ZMod m) : atOne (T i) n := by
  obtain ⟨g,f,hf,he⟩ := h
  rw [he i]
  exact hf.transport _
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.TwoFreeModulesResolvingAPrincipalQuotient
section



/-! # A two term free complex for the quotient by a principal ideal -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

abbrev principal (x : R) := Ideal.span ({x} : Set R)
abbrev freeOne (R : Type u) [CommRing R] : ModuleCat.{u} R := ModuleCat.of R R
abbrev residue (I : Ideal R) : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I)
def times (x : R) : freeOne R ⟶ freeOne R := ofHom (LinearMap.mul R R x)
def projection (I : Ideal R) : freeOne R ⟶ residue I := ofHom I.mkQ

theorem onto (I : Ideal R) : Epi (projection I) :=
  (ModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective

theorem presentation (x : R) (t : freeOne R) :
    projection (principal x) t = 0 ↔ ∃ b : freeOne R, times x b = t := by
  change Ideal.Quotient.mk (principal x) (t : R) = 0 ↔ ∃ b : R, x*b = (t : R)
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact exists_congr fun b ↦ eq_comm

theorem zeroComp (x : R) : times x ≫ projection (principal x) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact (presentation x (times x t)).mpr ⟨t,rfl⟩

def term (R : Type u) [CommRing R] : ℕ → ModuleCat.{u} R
  | 0 => freeOne R
  | 1 => freeOne R
  | _+2 => 0

def differential (x : R) : ∀ i, term R (i+1) ⟶ term R i
  | 0 => times x
  | _+1 => 0

def twoTerm (x : R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (term R) (differential x) (fun i ↦ by exact zero_comp)

theorem degreeOne (x : R) : (twoTerm x).d 1 0 = times x :=
  ChainComplex.of_d _ _ _ 0

theorem termsProjective (x : R) (i : ℕ) : Projective ((twoTerm x).X i) := by
  have h : Projective (freeOne R) :=
    ModuleCat.projective_of_free (M := freeOne R) (Basis.singleton Unit R)
  match i with
  | 0 => exact h
  | 1 => exact h
  | _+2 => exact (isZero_zero (ModuleCat.{u} R)).projective
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.ThePrincipalResolutionAndItsVanishingExtGroups
section


/-! # The principal resolution and the vanishing of its higher Ext groups -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

variable [IsDomain R] {x : R}

theorem firstInjective (hx : x ≠ 0) (t : (twoTerm x).X 1)
    (ht : (twoTerm x).d 1 0 t = 0) : t = 0 := by
  rw [degreeOne] at ht
  let y : R := t
  have he : x*y = 0 := ht
  exact (mul_eq_zero.mp he).resolve_left hx

theorem exactPositive (hx : x ≠ 0) (i : ℕ) :
    (twoTerm x).ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)]
  match i with
  | 0 =>
    rw [ShortComplex.moduleCat_exact_iff]
    intro t ht
    exact ⟨0, (map_zero _).trans (firstInjective hx t ht).symm⟩
  | j+1 => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (ModuleCat.{u} R))

omit [IsDomain R] in
def augmentation (x : R) : twoTerm x ⟶
    (ChainComplex.single₀ _).obj (residue (principal x)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨projection (principal x),by
    rw [degreeOne]; exact zeroComp x⟩

def resolution (hx : x ≠ 0) : ProjectiveResolution (residue (principal x)) where
  complex := twoTerm x
  projective := termsProjective x
  π := augmentation x
  quasiIso := ⟨fun n ↦ by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · constructor
        · rw [ShortComplex.moduleCat_exact_iff]
          intro y hy
          obtain ⟨z,hz⟩ := (presentation x y).mp hy
          refine ⟨z,?_⟩
          change ((twoTerm x).d 1 0) z = y
          rw [degreeOne]
          exact hz
        · exact onto (principal x)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · exact exactPositive hx _
      · apply ChainComplex.exactAt_succ_single_obj⟩

theorem extPrincipal (hx : x ≠ 0) (Y : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Ext R (ModuleCat.{u} R) (n+2)).obj
      (Opposite.op (residue (principal x)))).obj Y) := by
  refine IsZero.of_iso ?_ ((resolution hx).isoExt (n+2) Y)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  refine ShortComplex.exact_of_isZero_X₂ _ ?_
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  have hf : f = 0 := (isZero_zero (ModuleCat.{u} R)).eq_of_src _ _
  rw [hf]
  rfl
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.PassingFromExtOfAllPowersToLocalCohomology
section


/-! # From Ext for powers of an ideal to the local cohomology of the ring -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

abbrev groups (I : Ideal R) (n : ℕ) : ModuleCat.{u} R :=
  (localCohomology I n).obj (freeOne R)

abbrev extGroup (I : Ideal R) (n : ℕ) : ModuleCat.{u} R :=
  ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op (residue I))).obj (freeOne R)

theorem trivial (X : ModuleCat.{u} R) : IsZero X ↔ Subsingleton X := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have hz : ∀ x : X, x = 0 := fun x ↦
      congrArg (fun f : X ⟶ X ↦ f.hom x) h
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  · intro h
    exact ModuleCat.hom_ext (LinearMap.ext (fun _ ↦ h.elim _ _))

theorem ofPowers (h : ∀ j : ℕ, IsZero (extGroup (I^j) n)) :
    Subsingleton (groups I n) := by
  let D := localCohomology.diagram (localCohomology.idealPowersDiagram I) n
  let Y := freeOne R
  haveI : HasColimit D := localCohomology.hasColimitDiagram _ _
  apply (trivial _).mp
  refine IsZero.of_iso ?_ (colimitObjIsoColimitCompEvaluation D Y)
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro j
  exact (h j.unop.unop).eq_of_src _ _

theorem radical [IsNoetherianRing R] (h : I.radical = J.radical) (i : ℕ) :
    Subsingleton (groups I i) ↔ Subsingleton (groups J i) := by
  let e := (localCohomology.isoOfSameRadical h i).app (freeOne R)
  rw [← trivial,← trivial]
  exact ⟨fun h' ↦ h'.of_iso e.symm,fun h' ↦ h'.of_iso e⟩

theorem projectiveBot : Projective (residue (⊥ : Ideal R)) := by
  let e := (⊥ : Ideal R).quotEquivOfEqBot rfl
  exact ModuleCat.projective_of_free (M := residue (⊥ : Ideal R))
    ((Basis.singleton Unit R).map e.symm)

theorem projectiveTop : Projective (residue (⊤ : Ideal R)) := by
  apply IsZero.projective
  apply (trivial _).mpr
  change Subsingleton (R ⧸ (⊤ : Ideal R))
  infer_instance
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.VanishingForZeroAndPrincipalSupports
section


/-! # Vanishing for the zero ideal and for principal supports -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

theorem noEquations (n : ℕ) :
    Subsingleton (groups (⊥ : Ideal R) (n+1)) := by
  apply ofPowers
  intro j
  haveI : Projective (residue ((⊥ : Ideal R)^j)) := by
    cases j with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact projectiveTop
    | succ i =>
      rw [← Ideal.zero_eq_bot,zero_pow (Nat.succ_ne_zero _),Ideal.zero_eq_bot]
      exact projectiveBot
  exact isZero_Ext_succ_of_projective _ _ _

theorem oneEquation [IsDomain R] (x : R) (n : ℕ) :
    Subsingleton (groups (principal x) (n+2)) := by
  by_cases hx : x = 0
  · rw [show principal x = ⊥ from Ideal.span_singleton_eq_bot.mpr hx]
    exact noEquations _
  apply ofPowers
  intro j
  rw [principal,Ideal.span_singleton_pow]
  exact extPrincipal (pow_ne_zero j hx) _ _

theorem consEquations (x : R) (w : Fin n → R) :
    equations (Fin.cons x w) = principal x ⊔ equations w := by
  unfold equations
  rw [Fin.range_cons, Ideal.span_insert]

theorem productEquations (x : R) (w : Fin n → R) :
    principal x * equations w = equations (fun i ↦ x*w i) := by
  unfold principal equations
  rw [Ideal.span_mul_span]
  congr 1
  ext y
  simp [eq_comm]
  exact ⟨fun ⟨_,⟨i,rfl⟩,hi⟩ ↦ ⟨i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨_,⟨i,rfl⟩,hi⟩⟩

theorem intersectSupport (x : R) (w : Fin n → R) :
    (principal x ⊓ equations w).radical =
      (equations (fun i ↦ x*w i)).radical := by
  rw [← productEquations, Ideal.radical_inf, Ideal.radical_mul]
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.TheCanonicalChangeOfSupportMapOnLocalCohomology
section


/-! # Canonical maps on local cohomology induced by inclusions of supports -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

open localCohomology

def factors (h : I ≤ J) :
    ringModIdeals (idealPowersDiagram I) ⟶ ringModIdeals (idealPowersDiagram J) where
  app t := ofHom ((I^t.unop).mapQ (J^t.unop) LinearMap.id (pow_le_pow_left' h _))
  naturality := by
    intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (I^a.unop).mkQ_surjective x
    rfl

def pullExt (h : I ≤ J) (n : ℕ) :
    diagram (idealPowersDiagram J) n ⟶ diagram (idealPowersDiagram I) n :=
  whiskerRight (NatTrans.op (factors h)) (Ext R (ModuleCat.{u} R) n)

def enlarge (h : I ≤ J) (n : ℕ) : localCohomology J n ⟶ localCohomology I n :=
  have := hasColimitDiagram (idealPowersDiagram J) n
  have := hasColimitDiagram (idealPowersDiagram I) n
  colimMap (pullExt h n)

def restriction (h : I ≤ J) (n : ℕ) :
    groups J n →ₗ[R] groups I n :=
  ((enlarge h n).app (freeOne R)).hom

def pair (I J : Ideal R) (n : ℕ) :
    groups (I ⊔ J) n →ₗ[R] groups I n × groups J n :=
  (restriction le_sup_left n).prod (restriction le_sup_right n)

/-- The portion of the usual Mayer–Vietoris sequence at the sum ideal. -/
def MayerVietoris (R : Type u) [CommRing R] : Prop :=
  ∀ (I J : Ideal R) (n : ℕ), ∃ δ : groups (I ⊓ J) n →ₗ[R] groups (I ⊔ J) (n+1),
    Function.Exact δ (pair I J (n+1))

theorem vanishing_step (h : MayerVietoris R)
    (hI : Subsingleton (groups I (n+1))) (hJ : Subsingleton (groups J (n+1)))
    (hK : Subsingleton (groups (I ⊓ J) n)) :
    Subsingleton (groups (I ⊔ J) (n+1)) := by
  obtain ⟨δ,he⟩ := h I J n
  have hs : Function.Surjective δ := fun y ↦ (he y).mp (Subsingleton.elim _ _)
  exact hs.subsingleton
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.TheNumberOfGeneratorsBoundFromMayerVietoris
section


/-! # The number of generators bound by induction on supports -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

variable [IsNoetherianRing R] [IsDomain R]

theorem fromGenerators (h : MayerVietoris R) (w : Fin n → R) (hd : n < d) :
    Subsingleton (groups (equations w) d) := by
  induction n generalizing d with
  | zero =>
    rw [equations,Set.range_eq_empty,Ideal.span_empty]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact noEquations _
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [← Fin.cons_self_tail w,consEquations]
    exact vanishing_step h (oneEquation (w 0) r) (ih _ (by omega))
      ((radical (intersectSupport _ _) _).mpr (ih _ (by omega)))

theorem arithmeticRank (h : MayerVietoris R) (w : Fin n → R)
    (he : I.radical = (equations w).radical) (hd : n < d) :
    Subsingleton (groups I d) :=
  (radical he d).mpr (fromGenerators h w hd)
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.TheTwoTopDegreeTheoremsForCompleteLocalDomains
section


/-! # The top degree theorems for complete local domains -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

theorem quotientPositive (h : I ≤ J) [I.IsPrime] [J.IsPrime] (hne : I ≠ J)
    (h₀ : Ideal R) (hh : h₀ ≤ I) : 0 < ringKrullDim (R ⧸ h₀) := by
  let π := Ideal.Quotient.mk h₀
  have hi : (I.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hj : (J.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hh.trans h)
  have hlt : I.map π < J.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono h) (fun he ↦ hne ?_)
    exact (Ideal.comap_map_mk hh).symm.trans
      ((congrArg (Ideal.comap π) he).trans (Ideal.comap_map_mk (hh.trans h)))
  exact Order.krullDim_pos_iff.mpr
    ⟨(⟨_,hi⟩ : PrimeSpectrum (R ⧸ h₀)),⟨_,hj⟩,hlt⟩

/-- Mayer–Vietoris, Hartshorne–Lichtenbaum, and nonvanishing at the closed point.
The coefficients are the ambient ring in each case. See Brodmann and Rung,
Comment. Math. Helv. 61 (1986), (1.4)–(1.6). -/
structure ClassicalResults.{a} : Prop where
  sequence : ∀ (A : Type a) [CommRing A] [IsNoetherianRing A], MayerVietoris A
  vanish : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsAdicComplete (maximalIdeal A) A] (d : ℕ), ringKrullDim A = d →
    ∀ I : Ideal A, 0 < ringKrullDim (A ⧸ I) → Subsingleton (groups I d)
  nonzero : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (d : ℕ), 0 < d → ringKrullDim A = d → Nontrivial (groups (maximalIdeal A) d)

theorem ClassicalResults.closedPoint (C : ClassicalResults.{u}) [IsLocalRing R]
    [IsNoetherianRing R] (hd : ringKrullDim R = ↑(d+1)) (he : I.radical = maximalIdeal R) :
    Nontrivial (groups I (d+1)) := by
  have h := C.nonzero R (d+1) (by omega) hd
  have hm : (maximalIdeal R).IsPrime := inferInstance
  apply not_subsingleton_iff_nontrivial.mp
  exact fun ht ↦ not_subsingleton _ ((radical (he.trans hm.radical.symm) _).mp ht)
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.LocalCohomologyOfTheAmbientRingWithItsActualSupportMaps
section


/-! # The local cohomology of the ambient ring with its canonical maps -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured
open CategoryTheory CategoryTheory.Limits ModuleCat IsLocalRing Conormal
open scoped Classical ZeroObject
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {I J : Ideal R} {n d : ℕ}
namespace Cohomology

theorem ClassicalResults.localGroups (C : ClassicalResults.{u}) :
    LocalCohomology.{u} := by
  intro A _ _ _ _ _ t hd
  refine ⟨{
    H := fun I n ↦ ↥(groups I n)
    sequence := ?_
    vanishing := ?_
    topGroup := ?_
    bound := ?_ }⟩
  · intro I J
    obtain ⟨δ,hδ⟩ := C.sequence A I J t
    exact ⟨δ.toAddMonoidHom,(pair I J (t+1)).toAddMonoidHom,hδ⟩
  · intro I P hp hi hn
    exact C.vanish A (t+1) hd I (quotientPositive (le_maximalIdeal hp.ne_top) hn I hi)
  · intro I he
    exact C.closedPoint hd he
  · intro j w I he hj
    exact arithmeticRank (C.sequence A) w he hj
end Cohomology
end BUFM.Geometry.Parameters.Punctured

end
end


-- Positive.HeightBoundsFromTheThreeLocalCohomologyTheorems
section





/-! # Height bounds from local cohomology and regular sequences -/
noncomputable section
namespace BUFM.Patch
open Geometry Parameters IsLocalRing
universe u
theorem heights_from_local_cohomology (C : Punctured.Cohomology.ClassicalResults.{u}) :
    Heights.{u} := by
  have H := HeightBound.dimensions C.localGroups
  refine ⟨?_, H.krull, ?_, H.complete⟩
  · intro A _ _ _ m y hy
    obtain ⟨d,_,he⟩ := FlatCut.dimension H hy
    rw [he]
    exact_mod_cast Nat.le_add_left m d
  intro A _ _ _ Q hQ
  letI := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  obtain ⟨h,hh⟩ := Parameters.finite_height H Q
  obtain ⟨d,hd⟩ := Parameters.finite_dimension (R := A ⧸ Q) H
  exact ⟨h,d,hh,hd,by rw [Nat.cast_add,← hh,← hd]; exact Parameters.interval Q⟩

end BUFM.Patch

end
end


-- Positive.PositiveCharacteristicCoefficients
section


/-! # Arbitrary positive characteristic over a finite residue field -/
noncomputable section
namespace BUFM.PositiveBG.Boston
open Matrix Module IsLocalRing Primes
universe u v
set_option maxHeartbeats 1800000
variable {K : Type u} [Field K] {p n : ℕ} {A : Type v} [CommRing A] [IsLocalRing A]
    {S : Set (Place K)}

variable [Finite (ResidueField A)] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A]

/-- The numerical characteristic in the arithmetic statement need
only be nonzero. The coefficient prime is the residue characteristic. -/
theorem coefficients_of_positive (h : ringChar A ≠ 0) :
    Coefficients A (ringChar (ResidueField A)) := by
  let p := ringChar (ResidueField A)
  haveI : CharP (ResidueField A) p := ringChar.charP _
  have hp : p.Prime := CharP.char_is_prime (ResidueField A) p
  refine ⟨hp,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd h p hp.ne_one
  have hu : IsUnit (m:A) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    exact mt (CharP.cast_eq_zero_iff (ResidueField A) p m).mp hm
  have hz : ((ringChar A):A) = 0 := (ringChar.spec A _).mpr dvd_rfl
  rw [he,Nat.cast_mul,Nat.cast_pow,hu.mul_left_eq_zero] at hz
  refine ⟨e,Nat.pos_of_ne_zero ?_,hz⟩
  intro h₀
  rw [h₀,pow_zero] at hz
  exact one_ne_zero hz
end BUFM.PositiveBG.Boston

end
end


-- Positive.TwoFlagSpacesOverIsomorphicGroups
section



/-! # Pullback on complete flags for an isomorphism of topological groups -/
noncomputable section
namespace BUFM.Jacquet.Rect
open Matrix Module Control Series
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {G H F : Type u} [Group G] [Group H] [Field F]
    [TopologicalSpace G] [TopologicalSpace H]
    {B : Subgroup G} {C : Subgroup H} {R : Set G} {T : Set H}
    {f : G →* H} {g : H →* G}

structure FlagChange (f : G →* H) (g : H →* G) (B : Subgroup G) (C : Subgroup H)
    (R : Set G) (T : Set H) : Prop where
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y
  cont : Continuous f
  back : Continuous g
  first : ∀ b : B, f b.val ∈ C
  second : ∀ c : C, g c.val ∈ B
  steps : ∀ t ∈ R, f t ∈ T
  steps' : ∀ t ∈ T, g t ∈ R

namespace FlagChange
variable (a : FlagChange f g B C R T)

def reverse (a : FlagChange f g B C R T) : FlagChange g f C B T R :=
  ⟨a.right,a.left,a.back,a.cont,a.second,a.first,a.steps',a.steps⟩

theorem pull (a : FlagChange f g B C R T) (F : Type u) [Field F] :
    Pullback f (1 : B →* F) (1 : C →* F) :=
  ⟨a.cont, fun y ↦ ⟨g y,a.right y⟩,a.first,fun _ ↦ rfl⟩

def full (a : FlagChange f g B C R T) (F : Type u) [Field F] :
    flags C F ≃ₗ[F] flags B F :=
  LinearEquiv.ofLinear (a.pull F).onFunctions (a.reverse.pull F).onFunctions (by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun t ↦ congrArg x.val (a.left t))) (by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun t ↦ congrArg x.val (a.right t)))

end FlagChange
end BUFM.Jacquet.Rect

end
end


-- Positive.TransportOfParabolicPullbacks
section




/-! # Taking the quotient by pullbacks from partial flags -/
noncomputable section
namespace BUFM.Jacquet.Rect
open Matrix Module Control Series
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {G H F : Type u} [Group G] [Group H] [Field F]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Subgroup G} {C : Subgroup H} {R : Set G} {T : Set H}
    {f : G →* H} {g : H →* G}

namespace FlagChange
variable (a : FlagChange f g B C R T)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem forget_image (a : FlagChange f g B C R T) (F : Type u) [Field F] :
    (forget C T F).map (a.full F) = forget B R F := by
  unfold forget
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨b,hb,hy⟩,rfl⟩
    refine ⟨g b,a.steps' _ hb,fun z ↦ ?_⟩
    change y.val (f (g b*z)) = y.val (f z)
    rw [map_mul,a.right,hy]
  · rintro ⟨b,hb,hx⟩
    refine ⟨a.reverse.full F x,⟨f b,a.steps _ hb,fun z ↦ ?_⟩,?_⟩
    · change x.val (g (f b*z)) = x.val (g z)
      rw [map_mul,a.left,hx]
    exact (a.full F).apply_symm_apply x

def onSpecial (a : FlagChange f g B C R T) (F : Type u) [Field F] :
    special C T F ≃ₗ[F] special B R F :=
  FieldChange.quotient (j:=RingEquiv.refl F) (a.full F) (a.forget_image F)

end FlagChange
end BUFM.Jacquet.Rect

end
end


-- Positive.TheTwistOnTheFlagQuotient
section


/-! # Intertwining the twisted right translations on the special quotient -/
noncomputable section
namespace BUFM.Jacquet.Rect
open Matrix Module Control Series
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {G H F : Type u} [Group G] [Group H] [Field F]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Subgroup G} {C : Subgroup H} {R : Set G} {T : Set H}
    {f : G →* H} {g : H →* G}

namespace FlagChange
variable (a : FlagChange f g B C R T)

theorem on_twist (a : FlagChange f g B C R T)
    {χ : G →* F} {ψ : H →* F} (h : ∀ t, χ t = ψ (f t)) (u : G) (x : special C T F) :
    a.onSpecial F (twisted C T ψ (f u) x) = twisted B R χ u (a.onSpecial F x) := by
  obtain ⟨y,rfl⟩ := (forget C T F).mkQ_surjective x
  change (forget B R F).mkQ (a.full F (shift C ψ (f u) y)) =
    (forget B R F).mkQ (shift B χ u (a.full F y))
  refine congrArg _ (Subtype.ext (funext fun t ↦ ?_))
  change ψ (f u) * y.val (f t * f u) = χ u * y.val (f (t*u))
  rw [h,map_mul]

end FlagChange
end BUFM.Jacquet.Rect

end
end


-- Positive.TheBorelTheoremsAndPerfectionModuloTheRadical
section



/-! # Two Borel theorems and perfectness of the quotient by the solvable radical -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

structure StructuralTheorems.{a} : Prop where
  conjugate : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ L S, geometricBorel H L →
    geometricBorel H S → ∃ x ∈ H, pre x S = L
  cover : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ a ∈ H, ∃ B, geometricBorel H B ∧ a ∈ B
  perfect : Radical.PerfectQuotients.{a}

theorem StructuralTheorems.borel (h : StructuralTheorems.{u}) : BorelStructure.{u} where
  conjugate := h.conjugate
  cover := h.cover
  product := by
    intro k ι _ _ _ dd _ H hc ht hu
    let o := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    have he : o.toDecidableEq = dd := Subsingleton.elim _ _
    subst dd
    exact Radical.central_product h.perfect hc ht hu

end Components
end BUFM.SingleBlock

end
end


-- Positive.PeriodMatricesOverTheCoefficientTensorProduct
section


/-! # Direct sums, change of scalars and invertibility over coefficient rings -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

/-- The block diagonal map over a commutative ring, including a period
ring tensored with an algebraic coefficient field. -/
def block (e : Fin n ≃ Index d) (R : Type v) [CommRing R] :
    Blocks d R →* Matrix (Fin n) (Fin n) R where
  toFun M := (blockDiagonal' M).submatrix e e
  map_one' := by rw [blockDiagonal'_one,submatrix_one_equiv]
  map_mul' M N := by rw [submatrix_mul_equiv,← blockDiagonal'_mul]; rfl

variable (e : Fin n ≃ Index d)

def sumBasis (X : ∀ i, GL (Fin (d i)) R) : GL (Fin n) R :=
  let Q : (Blocks d R)ˣ := ⟨fun i ↦ (X i).val,fun i ↦ (X i).inv,
      funext fun i ↦ (X i).val_inv,funext fun i ↦ (X i).inv_val⟩
  Units.map (block e R) Q

theorem change (i : R →+* R') (M : Blocks d R) :
    i.mapMatrix (block e R M) = block e R' (fun j ↦ i.mapMatrix (M j)) := by
  change ((blockDiagonal' M).map i).submatrix e e = _
  rw [blockDiagonal'_map M i (map_zero i)]
  rfl

theorem diagonal_blocks (a : ∀ i, Fin (d i) → R) :
    diagonal (fun j ↦ a (e j).1 (e j).2) = block e R (fun i ↦ diagonal (a i)) := by
  change _ = (blockDiagonal' (fun i ↦ diagonal (a i))).submatrix e e
  rw [blockDiagonal'_diagonal,submatrix_diagonal_equiv]
  rfl

theorem change_source (i : F →+* R) (M : Blocks d F) :
    i.mapMatrix (sumMap F e M) = block e R (fun j ↦ i.mapMatrix (M j)) :=
  change e i M

theorem scale (i : R →+* R') (c : R) (X : Matrix (Fin n) (Fin n) R) :
    i.mapMatrix (c • X) = i c • i.mapMatrix X := by
  ext a b
  exact map_mul i c (X a b)

def scaled (x : Rˣ) (X : GL (Fin n) R) : GL (Fin n) R :=
  ⟨x.val • X.val,x.inv • X.inv,by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,x.val_inv,one_smul,X.val_inv],by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,x.inv_val,one_smul,X.inv_val]⟩

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end
