import CoreBatch00497
import CoreBatch00480
import CoreBatch00388
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.Basic
import CoreBatch00298
import CoreBatch00492
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import CoreBatch00425
import CoreBatch00487
import CoreBatch00256


-- Positive.TheSpecialRepresentationOverIsomorphicFields
section




/-! # The Steinberg quotient under a change of local field -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Topology Filter Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {P Q : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} {w : F} {χ : ι → Q.Fˣ →* F}
    {D : Frame P ι n} {D' : Frame Q ι n} {d : P.Valuation} {d' : Q.Valuation}

variable [TopologicalSpace P.F] [TopologicalSpace Q.F] [IsTopologicalRing P.F] [IsTopologicalRing Q.F]
    {V : Type u} [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* Module.End F V} {s : GL ι Q.F →* Module.End F V}

namespace FieldChange
variable (a : FieldChange d d') (hr : ∀ g, r g = s (a.matrices g))


open Jacquet.Rect Steinberg Pattern

include hr in
theorem special_from_target (hs : IsSteinberg Q.O s) : IsSteinberg P.O r := by
  obtain ⟨χ,hu,D,hD⟩ := hs
  let b := a.on_flags ι
  let L := b.onSpecial F
  let χ' := χ.comp a.units
  refine ⟨χ',a.unramified hu,L.symm.trans D,?_⟩
  intro t x
  let δ := χ.comp (GeneralLinearGroup.det (n:=ι))
  let δ' := χ'.comp (GeneralLinearGroup.det (n:=ι))
  have ht : ∀ g, δ' g = δ (a.matrices g) := fun g ↦ congrArg χ (a.on_determinant g)
  change D (L.symm (twisted _ _ δ' t x)) = r t (D (L.symm x))
  rw [hr,← hD]
  apply congrArg D
  apply L.injective
  rw [L.apply_symm_apply]
  symm
  exact (b.on_twist ht t (L.symm x)).trans
    (congrArg (twisted _ _ δ' t) (L.apply_symm_apply x))
end FieldChange

end BUFM.Control.Panel

end
end


-- Positive.AligningTwoEmbeddingsOfANormalSubfield
section


/-! # Comparison of embeddings and inverse images of normal fields -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open IntermediateField
universe u v
set_option maxHeartbeats 1200000
theorem compare_embeddings {k : Type u} {L : Type v} {Y : Type*}
    [Field k] [Field L] [Field Y] [Algebra k L] [Normal k L] [Algebra k Y]
    (a b : L →ₐ[k] Y) :
    ∃ σ : L ≃ₐ[k] L, ∀ x, a (σ x) = b x := by
  letI : Algebra L Y := a.toRingHom.toAlgebra
  letI : IsScalarTower k L Y := IsScalarTower.of_algebraMap_eq fun x ↦ (a.commutes x).symm
  exact ⟨b.restrictNormal' L, b.restrictNormal_commutes L⟩

theorem normal_inverse_image {k : Type u} {L : Type v} {Y : Type*}
    [Field k] [Field L] [Field Y] [Algebra k L] [Normal k L] [Algebra k Y]
    (a : L →ₐ[k] Y) (S : IntermediateField k Y) [Normal k S] :
    Normal k (S.comap a) := by
  letI : Normal k a.fieldRange := Normal.of_algEquiv (AlgEquiv.ofInjectiveField a)
  letI : Normal k ((S.comap a).map a) := by
    rw [map_comap_eq]
    infer_instance
  exact Normal.of_algEquiv ((S.comap a).equivMap a).symm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.GeneratingAFiniteGaloisGroupFromTheFixedElements
section



/-! # Generation of a finite group of field automorphisms by a single element -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open IntermediateField
universe u v
set_option maxHeartbeats 1200000
theorem powers_from_fixed_scalars {k : Type u} {L : Type v}
    [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    (σ : L ≃ₐ[k] L) (h : ∀ x, σ x = x → ∃ c : k, algebraMap k L c = x)
    (g : L ≃ₐ[k] L) : g ∈ Submonoid.powers σ := by
  let H := Subgroup.zpowers σ
  have he : fixedField H = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact IntermediateField.mem_bot.mpr
      (h x ((mem_fixedField_iff H x).mp hx σ (Subgroup.mem_zpowers σ)))
  have ht : H = ⊤ := by
    rw [← fixingSubgroup_fixedField H,he,fixingSubgroup_bot]
  apply (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.mpr
  change g ∈ H
  rw [ht]
  trivial
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.SimultaneousReindexingOfGeneralLinearAndUnitaryGroups
section


/-! # Change of matrix coordinates for the ambient and unitary groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 540000
namespace ChangeBasis
variable {ι κ R : Type u} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ] [CommRing R]

def gl (e : ι ≃ κ) (R : Type u) [CommRing R] : GL ι R ≃* GL κ R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toRingEquiv.toMulEquiv

theorem entry (e : ι ≃ κ) (g : GL ι R) (i j : κ) :
    (gl e R g).val i j = g.val (e.symm i) (e.symm j) := rfl

theorem continuous_gl [TopologicalSpace R] (e : ι ≃ κ) :
    Continuous (gl e R) := by
  refine Units.continuous_iff.mpr ⟨continuous_matrix (fun i j ↦ ?_),
    continuous_matrix (fun i j ↦ ?_)⟩
  · exact (Units.continuous_val (M:=Matrix ι ι R)).matrix_elem (e.symm i) (e.symm j)
  · exact (Units.continuous_coe_inv (M:=Matrix ι ι R)).matrix_elem (e.symm i) (e.symm j)

theorem gl_mem (e : ι ≃ κ) (σ : R ≃+* R) (g : GL ι R)
    (h : g ∈ Hermitian.subgroup σ ι) : gl e R g ∈ Hermitian.subgroup σ κ := by
  rw [Hermitian.membership,← map_inv]
  ext i j
  rw [entry,Hermitian.membership.mp h]
  rfl

def unitary (e : ι ≃ κ) (σ : R ≃+* R) :
    Hermitian.subgroup σ ι ≃* Hermitian.subgroup σ κ where
  toFun g := ⟨gl e R g.val,gl_mem e σ _ g.prop⟩
  invFun g := ⟨gl e.symm R g.val,gl_mem e.symm σ _ g.prop⟩
  left_inv g := Subtype.ext ((gl e R).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((gl e R).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul (gl e R) g.val h.val)

theorem continuous_unitary [TopologicalSpace R] (e : ι ≃ κ) (σ : R ≃+* R) :
    Continuous (unitary e σ) :=
  ((continuous_gl e).comp continuous_subtype_val).subtype_mk _

end ChangeBasis
end BUFM.PositiveBG

end
end


-- Positive.TwoBijectionsOfTheBasesDifferByAnInnerAutomorphism
section


/-! # An explicit intertwiner for two choices of the row bijection -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 540000
namespace ChangeBasis
variable {ι κ R : Type u} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ] [CommRing R]

def switch (a b : ι ≃ κ) (R : Type u) [CommRing R] : GL κ R where
  val := (1 : Matrix ι ι R).submatrix b.symm a.symm
  inv := (1 : Matrix ι ι R).submatrix a.symm b.symm
  val_inv := by rw [submatrix_mul_equiv,one_mul,submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv,one_mul,submatrix_one_equiv]

theorem switch_intertwines (a b : ι ≃ κ) (g : GL ι R) :
    switch a b R * gl a R g = gl b R g * switch a b R := by
  apply Units.ext
  change (1 : Matrix ι ι R).submatrix b.symm a.symm * g.val.submatrix a.symm a.symm =
    g.val.submatrix b.symm b.symm * (1 : Matrix ι ι R).submatrix b.symm a.symm
  rw [submatrix_mul_equiv,submatrix_mul_equiv,one_mul,mul_one]

variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem otherBasis (a b : ι ≃ κ) (r : GL ι R →* Module.End F W) (s : GL κ R →* Module.End F V)
    (p : W ≃ₗ[F] V) (h : ∀ g x, p (r g x) = s (gl a R g) (p x)) :
    ∃ q : W ≃ₗ[F] V, ∀ g x, q (r g x) = s (gl b R g) (q x) := by
  let t := switch a b R
  let L : V ≃ₗ[F] V := {
    toLinearMap := s t
    invFun := s t⁻¹
    left_inv := fun x ↦ by change s t⁻¹ (s t x) = x; rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    right_inv := fun x ↦ by change s t (s t⁻¹ x) = x; rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] }
  refine ⟨p.trans L,fun g x ↦ ?_⟩
  change s (switch a b R) (p (r g x)) = s (gl b R g) (s (switch a b R) (p x))
  rw [h,← Module.End.mul_apply,← map_mul,switch_intertwines,map_mul,Module.End.mul_apply]

end ChangeBasis
end BUFM.PositiveBG

end
end


-- Positive.TheConvolutionProductOnTheHyperspecialFixedLine
section


/-! # The unit and the product of bi-invariant test functions on a common vector -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

def identitySphere (F : Type u) [Field F] (K : Subgroup G) : Spheres F K :=
  ⟨origin F K,origin_fixed F K⟩

def multiplySphere (a b : Spheres F K) : Spheres F K :=
  ⟨act (perm F K) a.val b.val,act_mem_fixed a b.prop⟩

theorem evaluate_product (a b : Spheres F K)
    (hx : x ∈ FixSpace (r.comp K.subtype)) :
    evaluate r K x (multiplySphere a b).val =
      evaluate r K (evaluate r K x b.val) a.val :=
  evaluate_map (evaluate r K x) (evaluate_perm hx) b.val a.val

theorem product_on_vector {a b : Spheres F K} {c d : F}
    (hx : x ∈ FixSpace (r.comp K.subtype))
    (ha : evaluate r K x a.val = c • x) (hb : evaluate r K x b.val = d • x) :
    evaluate r K x (multiplySphere a b).val = (c*d) • x := by
  rw [evaluate_product _ _ hx,hb,evaluate_smul,ha,smul_smul,mul_comm]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.AConvolutionPolynomialWithPrescribedValuesOnAllJointEigenvectors
section



/-! # A single spherical element realizing a polynomial in the given eigenvalues -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

theorem polynomial_on_joint_vectors {A ι : Type*} [CommRing A] (j : A →+* F)
    (T : ι → Spheres F K) (p : MvPolynomial ι A) :
    ∃ b : Spheres F K, ∀ {W : Type u} [AddCommGroup W] [Module F W]
      (r : G →* End F W) (x : W), x ∈ FixSpace (r.comp K.subtype) →
      ∀ a : ι → A, (∀ i, evaluate r K x (T i).val = j (a i) • x) →
        evaluate r K x b.val = j (MvPolynomial.eval a p) • x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨j c • identitySphere F K,?_⟩
    intro W _ _ r x hx a _
    change evaluate r K x (j c • origin F K) = _
    rw [map_smul,evaluate_origin hx,MvPolynomial.eval_C]
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨b+d,?_⟩
    intro W _ _ r x hx a ha
    change evaluate r K x (b.val+d.val) = _
    rw [map_add,hb r x hx a ha,hd r x hx a ha,map_add,map_add,add_smul]
  | mul_X p i hp =>
    obtain ⟨b,hb⟩ := hp
    refine ⟨multiplySphere b (T i),?_⟩
    intro W _ _ r x hx a ha
    rw [map_mul,MvPolynomial.eval_X,map_mul]
    exact product_on_vector hx (hb r x hx a ha) (ha i)

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.InterpolationInAllElementarySymmetricFunctionsWithMultiplicity
section


/-! # The elementary symmetric generators evaluated at any multiset of roots -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

theorem polynomial_in_elementary {A : Type*} [CommRing A] {n : ℕ}
    {p : MvPolynomial (Fin n) A} (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin n) A, ∀ a : Fin n → A,
      MvPolynomial.eval a p =
        MvPolynomial.eval (fun i : Fin n ↦ (Finset.univ.val.map a).esymm (i.val+1)) q := by
  obtain ⟨q,hq⟩ := MvPolynomial.esymmAlgHom_fin_surjective A (n:=n) (m:=n) le_rfl ⟨p,hp⟩
  have he : MvPolynomial.bind₁ (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) A (i.val+1)) q = p := by
    rw [MvPolynomial.bind₁,← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val hq
  refine ⟨q,fun a ↦ ?_⟩
  rw [← he,← MvPolynomial.coe_aeval_eq_eval,← MvPolynomial.coe_aeval_eq_eval]
  change MvPolynomial.aeval a _ = MvPolynomial.aeval _ q
  rw [MvPolynomial.aeval_bind₁]
  simp_rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.ASphericalFunctionForAnySymmetricPolynomialInTheRoots
section


/-! # Realizing all symmetric polynomials on a common system of eigenvectors -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

theorem symmetric_on_vectors {A : Type*} [CommRing A] {n : ℕ} (j : A →+* F)
    (T : Fin n → Spheres F K) {p : MvPolynomial (Fin n) A} (hp : p.IsSymmetric) :
    ∃ b : Spheres F K, ∀ {W : Type u} [AddCommGroup W] [Module F W]
      (r : G →* End F W) (x : W), x ∈ FixSpace (r.comp K.subtype) →
      ∀ a : Fin n → A, (∀ i, evaluate r K x (T i).val =
          j ((Finset.univ.val.map a).esymm (i.val+1)) • x) →
        evaluate r K x b.val = j (MvPolynomial.eval a p) • x := by
  obtain ⟨q,hq⟩ := polynomial_in_elementary hp
  obtain ⟨b,hb⟩ := polynomial_on_joint_vectors j T q
  refine ⟨b,?_⟩
  intro W _ _ r x hx a ha
  rw [hq a]
  exact hb r x hx _ ha

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheTraceOnAnIrreducibleWithOneSphericalLine
section



/-! # Reading the trace of a spherical function from its eigenvalue on the fixed line -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

theorem trace_on_unique_line (hl : SphericalLine.oneLine r K) (he : HasEigen r b c) :
    sphericalTrace r b = c := by
  obtain ⟨x,hx,hk,he⟩ := he
  let v : FixSpace (r.comp K.subtype) := ⟨x,hk⟩
  have hv : v ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have hd : finrank F (FixSpace (r.comp K.subtype)) = 1 := by
    apply (finrank_eq_one_iff_of_nonzero' v hv).mpr
    intro w
    obtain ⟨a,ha⟩ := hl x hk hx w.val w.prop
    exact ⟨a,Subtype.ext ha⟩
  have h := LinearMap.congr_fun (on_line hd (onFixed r b)) v
  have hh : act r b.val x = sphericalTrace r b • x := congrArg Subtype.val h
  exact smul_left_injective F hx (hh.symm.trans he)

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.EvaluatingAnInvariantCosetVectorAcrossADoubleCoset
section


/-! # The coordinate of a coset vector on a double coset -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

variable {σ : G →* G}
theorem perm_at (g h : G) (x : Space F K) :
    perm F K g x (h : G ⧸ K) = x ((g⁻¹ * h : G) : G ⧸ K) := by
  have hi : Function.Injective (fun c : G ⧸ K ↦ g • c) := MulAction.injective g
  have he := Finsupp.mapDomain_apply hi x ((g⁻¹*h : G) : G ⧸ K)
  change perm F K g x ((g * (g⁻¹*h) : G) : G ⧸ K) = _ at he
  rwa [mul_inv_cancel_left] at he

theorem at_double (a : Spheres F K) (g : G) (k l : K) :
    a.val ((k.val * g * l.val : G) : G ⧸ K) = a.val (g : G ⧸ K) := by
  have hf : perm F K k.val a.val = a.val := a.prop k
  have ht := congrArg (fun p : Space F K ↦ p ((k.val*g*l.val : G) : G ⧸ K)) hf
  dsimp only at ht
  rw [perm_at, mul_assoc,inv_mul_cancel_left] at ht
  have he : (g : G ⧸ K) = ((g * l.val : G) : G ⧸ K) :=
    QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left];exact l.prop)
  rw [mul_assoc]
  exact ht.symm.trans (congrArg a.val he.symm)

structure Reversal (K : Subgroup G) (σ : G →* G) : Prop where
  twice : Function.Involutive σ
  stable : ∀ g, ∃ k l : K, (σ g)⁻¹ = k.val * g * l.val

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheMinusculeSphericalElementIsIndependentOfAllRepresentatives
section




/-! # Independence of the index subset and of the chosen right cosets -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}



open Jacquet.CosetSpace Module
open scoped Classical
set_option maxHeartbeats 4800000

theorem switch_representatives {D' : Places ι j} {Y : Type u} [Fintype Y]
    (R : OrdinaryReps (P.hyp ι) (step P D.val) X)
    (T : OrdinaryReps (P.hyp ι) (step P D'.val) Y)
    {x : V} (hx : x ∈ FixSpace (r.comp (P.hyp ι).subtype)) :
    evaluate r (P.hyp ι) x (doubleCoset F R).val = (∑ y, r (T.line y)) x := by
  change act r (doubleCoset F R).val x = _
  rw [doubleCoset_action R hx,LinearMap.sum_apply,LinearMap.sum_apply]
  let e := (enumeration R).trans (enumeration T).symm
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨a,ha⟩ := choose_matrix R i
  obtain ⟨b,hb⟩ := choose_matrix T (e i)
  have h : enumeration T (e i) = enumeration R i :=
    (enumeration T).apply_symm_apply _
  have hx' : ∀ k : P.hyp ι, r k.val x = x := hx
  rw [ha,hb,h,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hx',hx']

end BUFM.Isobaric.Chamber

end
end


-- Positive.TheFixedSpaceAndItsLineUnderAnIsomorphismOfGroupPairs
section


/-! # Transport of the invariant space through a chosen group isomorphism -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

variable {L : Subgroup H} (u : G ≃* H) (h : ∀ g, u g ∈ L ↔ g ∈ K)

include h in
theorem fixed_on_image (R : H →* End F V) (x : V) :
    x ∈ FixSpace ((R.comp u.toMonoidHom).comp K.subtype) ↔
      x ∈ FixSpace (R.comp L.subtype) := by
  constructor
  · intro hx l
    have hg : u.symm l.val ∈ K := (h _).mp (by rw [u.apply_symm_apply];exact l.prop)
    have he : R (u (u.symm l.val)) x = x := hx ⟨_,hg⟩
    rwa [u.apply_symm_apply] at he
  · intro hx k
    exact hx ⟨u k.val,(h k.val).mpr k.prop⟩

include h in
theorem fixed_one_line {R : H →* End F V} (hf : SphericalLine.oneLine R L) :
    SphericalLine.oneLine (R.comp u.toMonoidHom) K :=
  fun x hx hx0 y hy ↦ hf x ((fixed_on_image u h R x).mp hx) hx0 y ((fixed_on_image u h R y).mp hy)

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.ACompleteMinusculeTransversalIndexedByTheResidueGrassmannian
section


/-! # A choice of cosets depending only on the rank and the size of the subset -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}



open Jacquet.CosetSpace Module
open scoped Classical
set_option maxHeartbeats 4800000

def representativesOnCells (P : Panel.Place.{u}) (D : Places ι j) :
    OrdinaryReps (P.hyp ι) (step P D.val) (Chart ι P.K j) := by
  choose c hc using reaches P D
  refine ⟨c,?_,?_⟩
  · intro g
    have hs : finrank P.K (move (P.reduction g) (flat P.K D.val)) + j = Fintype.card ι := by
      rw [move_dim,flat,graph_dim,card_compl,size,Nat.sub_add_cancel
        (size D ▸ D.val.card_le_univ)]
    let a := (cells ι P.K j).symm ⟨_,hs⟩
    have he : plane a = move (P.reduction g) (flat P.K D.val) :=
      congrArg Subtype.val ((cells ι P.K j).apply_symm_apply _)
    have hv := (same_coset g (c a) D.val D.val).mpr (he.symm.trans (hc a).symm)
    exact ⟨a,⟨_,hv⟩,(mul_inv_cancel_left _ _).symm⟩
  · intro a b g h
    apply unique
    rw [← hc a,← hc b,← same_coset,h,inv_mul_cancel_left]
    exact g.prop

theorem places_exist (ι : Type u) [Fintype ι] (hj : j ≤ Fintype.card ι) :
    Nonempty (Places ι j) := by
  obtain ⟨I,hI,hi⟩ := Finset.exists_subset_card_eq (n:=j)
    (s:=(Finset.univ : Finset ι)) (by simpa using hj)
  exact ⟨⟨I,mem_powersetCard.mpr ⟨hI,hi⟩⟩⟩

end BUFM.Isobaric.Chamber

end
end


-- Positive.SwappingTheArgumentsOfASphericalKernel
section


/-! # Reversal and exchange of the two cosets in an invariant kernel -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

variable {σ : G →* G}
variable (d : Reversal K σ)
include d

theorem Reversal.mem {g : G} (hg : g ∈ K) : σ g ∈ K := by
  obtain ⟨k,l,he⟩ := d.stable g
  exact K.inv_mem_iff.mp (he.symm ▸ K.mul_mem (K.mul_mem k.prop hg) l.prop)

theorem Reversal.congr {g h : G} (e : (g : G ⧸ K) = (h : G ⧸ K)) :
    (σ g : G ⧸ K) = (σ h : G ⧸ K) := by
  have he := d.mem (QuotientGroup.eq.mp e)
  rw [map_mul,map_inv] at he
  exact QuotientGroup.eq.mpr he

theorem Reversal.swap (a : Spheres F K) (g h : G) :
    perm F K g a.val (σ h : G ⧸ K) = perm F K h a.val (σ g : G ⧸ K) := by
  rw [perm_at,perm_at]
  obtain ⟨k,l,he⟩ := d.stable (h⁻¹ * σ g)
  rw [map_mul,map_inv,d.twice g,mul_inv_rev,inv_inv] at he
  rw [he,at_double]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheNormalizedMinusculeFunctionsGiveTheElementarySymmetricValues
section


/-! # Cancellation of the residue cardinality power on the common spherical vector -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}



open Jacquet.CosetSpace Module
open scoped Classical
set_option maxHeartbeats 4800000

def normalizedSphere (P : Panel.Place.{u}) (w : Fˣ) (i : Fin (Fintype.card ι)) :
    Spheres F (P.hyp ι) :=
  let j := i.val + 1
  let d := Classical.choice (places_exist ι i.isLt)
  (w.val^(j*(Fintype.card ι-j)))⁻¹ • doubleCoset F (representativesOnCells P d)

theorem diagonalTest.normalized (h : diagonalTest P w z r) :
    ∃ x : V, x ≠ 0 ∧ x ∈ FixSpace (r.comp (P.hyp ι).subtype) ∧
      ∀ i : Fin (Fintype.card ι),
        evaluate r (P.hyp ι) x (normalizedSphere (ι:=ι) P w i).val =
          (Finset.univ.val.map z).esymm (i.val+1) • x := by
  obtain ⟨x,hx,hk,he⟩ := h
  refine ⟨x,hx,hk,fun i ↦ ?_⟩
  obtain ⟨D,Y,_,T,hT⟩ := he (i.val+1) (Nat.succ_pos _) i.isLt
  let d := Classical.choice (places_exist ι i.isLt)
  let a := w.val^((i.val+1)*(Fintype.card ι-(i.val+1)))
  have h0 : a ≠ 0 := pow_ne_zero _ w.ne_zero
  change evaluate r (P.hyp ι) x
    (a⁻¹ • (doubleCoset F (representativesOnCells P d)).val) = _
  rw [map_smul,switch_representatives _ T (r:=r) (x:=x) hk,hT,sphericalValues,smul_smul]
  exact congrArg (fun t : F ↦ t • x) (inv_mul_cancel_left₀ h0 _)

end BUFM.Isobaric.Chamber

end
end
