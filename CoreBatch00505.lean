import CoreBatch00500
import CoreBatch00492


-- Positive.PairingTheCosetsOverAnInvolutiveGroupMap
section


/-! # Pairing finite sums of cosets using the group involution -/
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
def twistPair (σ : G →* G) (y : Space F K) : Space F K →ₗ[F] F :=
  Finsupp.linearCombination F fun c : G ⧸ K ↦ y (σ c.out : G ⧸ K)

variable (d : Reversal K σ)
include d

theorem Reversal.single (g : G) (t : F) (x : Space F K) :
    twistPair σ x (Finsupp.single (g : G ⧸ K) t) = t * x (σ g : G ⧸ K) := by
  rw [twistPair,Finsupp.linearCombination_single,smul_eq_mul,d.congr (QuotientGroup.out_eq' _)]

theorem Reversal.single_right (g : G) (t : F) (x : Space F K) :
    twistPair σ (Finsupp.single (g : G ⧸ K) t) x = t * x (σ g : G ⧸ K) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,Finsupp.add_apply,mul_add]
  | single c a =>
    induction c using QuotientGroup.induction_on with
    | _ h =>
      have he : (g : G ⧸ K) = (σ h : G ⧸ K) ↔ (h : G ⧸ K) = (σ g : G ⧸ K) := by
        constructor <;> intro e <;> simpa only [d.twice _] using (d.congr e).symm
      rw [d.single,Finsupp.single_apply,Finsupp.single_apply,if_congr he rfl rfl]
      split <;> simp [mul_comm]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.AFormulaForEveryEntryOfTheCosetOperator
section


/-! # Symmetry of the pairing and evaluation of the operator away from the origin -/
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
theorem Reversal.symmetric (d : Reversal K σ) (x y : Space F K) :
    twistPair σ x y = twistPair σ y x := by
  induction x using Finsupp.induction_linear with
  | zero =>
    have hz : twistPair σ (0 : Space F K) = 0 := by
      apply Finsupp.lhom_ext
      intro a t
      simp [twistPair]
    rw [hz,LinearMap.zero_apply,map_zero]
  | add x x' hx hx' =>
    have he : twistPair σ (x+x') = twistPair σ x + twistPair σ x' := by
      apply Finsupp.lhom_ext
      intro a t
      simp only [twistPair,LinearMap.add_apply,Finsupp.linearCombination_single,
        Finsupp.add_apply,smul_add]
    rw [he,LinearMap.add_apply,hx,hx',map_add]
  | single c a =>
    induction c using QuotientGroup.induction_on with
    | _ g => rw [d.single_right,d.single]

theorem Reversal.evaluate_at (d : Reversal K σ) (a : Spheres F K)
    (x : Space F K) (g : G) :
    evaluate (perm F K) K a.val x (σ g : G ⧸ K) =
      twistPair σ (perm F K g a.val) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,map_add]
  | single c t =>
    induction c using QuotientGroup.induction_on with
    | _ h =>
      rw [evaluate_single a.prop,Finsupp.smul_apply,smul_eq_mul,d.single,d.swap a h g]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.CommutativityByAnAntiInvolutionFixingEveryDoubleCoset
section


/-! # The spherical algebra for a group with a double coset reversal is commutative -/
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
theorem Reversal.central (d : Reversal K σ) (b : Spheres F K) : Central b := by
  intro a
  ext c
  induction c using QuotientGroup.induction_on with
  | _ t =>
    obtain ⟨g,rfl⟩ := d.twice.surjective t
    have h := d.swap (multiplySphere b a) 1 g
    change perm F K 1 (evaluate (perm F K) K a.val b.val) (σ g : G ⧸ K) =
      perm F K g (evaluate (perm F K) K a.val b.val) (σ 1 : G ⧸ K) at h
    rw [map_one (perm F K),Module.End.one_apply,← evaluate_perm a.prop,
      d.evaluate_at a _ 1,map_one (perm F K),Module.End.one_apply] at h
    rw [h,d.evaluate_at,d.symmetric]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.PullingBackTheReversalAlongAnIsomorphismOfGroupPairs
section



/-! # Transport of the double coset property along an isomorphism -/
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
theorem Reversal.transport {σ : H →* H} (d : Reversal L σ) :
    Reversal K (u.symm.toMonoidHom.comp (σ.comp u.toMonoidHom)) where
  twice g := by
    change u.symm (σ (u (u.symm (σ (u g))))) = g
    rw [u.apply_symm_apply,d.twice,u.symm_apply_apply]
  stable g := by
    obtain ⟨k,l,he⟩ := d.stable (u g)
    let w (a : L) : K := ⟨u.symm a.val,(h _).mp (by rw [u.apply_symm_apply];exact a.prop)⟩
    refine ⟨w k,w l,?_⟩
    change (u.symm (σ (u g)))⁻¹ = u.symm k.val * g * u.symm l.val
    rw [← map_inv,he,map_mul,map_mul,u.symm_apply_apply]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheRankOfTheTransportedHyperspecialSpace
section


/-! # Spherical dimension for the pulled back representation -/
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

open Parabolic

theorem fixed_rank (hf : SphericalLine.oneLine r K) (hx : HasFixed (r.comp K.subtype)) :
    finrank F (FixSpace (r.comp K.subtype)) = 1 := by
  obtain ⟨x,hx,hk⟩ := hx
  let v : FixSpace (r.comp K.subtype) := ⟨x,hk⟩
  apply (finrank_eq_one_iff_of_nonzero' v (fun e ↦ hx (congrArg Subtype.val e))).mpr
  intro w
  obtain ⟨c,hc⟩ := hf x hk hx w.val w.prop
  exact ⟨c,Subtype.ext hc⟩

include h in
theorem rank_on_image {R : H →* End F V} (hf : SphericalLine.oneLine R L)
    (hx : HasFixed (R.comp L.subtype)) :
    finrank F (FixSpace ((R.comp u.toMonoidHom).comp K.subtype)) = 1 := by
  apply fixed_rank (fixed_one_line u h hf)
  obtain ⟨x,hx,hk⟩ := hx
  exact ⟨x,hx,(fixed_on_image u h R x).mpr hk⟩

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.PullingABiinvariantFunctionAcrossAPairOfIsomorphicGroups
section


/-! # Transport of test functions by evaluation at the base coset -/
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
theorem reverse_subgroup (x : H) : u.symm x ∈ K ↔ x ∈ L := by
  rw [← h,u.apply_symm_apply]

def pullSphere (h : ∀ g, u g ∈ L ↔ g ∈ K) (b : Spheres F L) : Spheres F K := by
  let r := (perm F K).comp u.symm.toMonoidHom
  have hx : origin F K ∈ FixSpace (r.comp L.subtype) :=
    (fixed_on_image u.symm (reverse_subgroup u h) (perm F K) _).mpr (origin_fixed F K)
  refine ⟨evaluate r L (origin F K) b.val,?_⟩
  have hb := act_mem_fixed b hx
  intro g
  have e : perm F K (u.symm (u g.val)) (act r b.val (origin F K)) =
      act r b.val (origin F K) := hb ⟨_,(h _).mpr g.prop⟩
  rwa [u.symm_apply_apply] at e

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheActionOfATransportedSphericalFunctionOnEveryFixedVector
section


/-! # Compatibility with evaluation and with the prescribed eigenvalue -/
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

theorem evaluate_pull {R : H →* End F V} (b : Spheres F L)
    (hx : x ∈ FixSpace (R.comp L.subtype)) :
    evaluate (R.comp u.toMonoidHom) K x (pullSphere u h b).val =
      evaluate R L x b.val := by
  let q := R.comp u.toMonoidHom
  have hk := (fixed_on_image u h R x).mpr hx
  have he : ∀ g w, evaluate q K x (((perm F K).comp u.symm.toMonoidHom) g w) =
      R g (evaluate q K x w) := by
    intro g w
    rw [MonoidHom.comp_apply,evaluate_perm hk]
    change R (u (u.symm g)) _ = _
    rw [u.apply_symm_apply]
  exact (evaluate_map (evaluate q K x) he (origin F K) b.val).trans
    (congrArg (fun z ↦ evaluate R L z b.val) (evaluate_origin hk))

theorem eigen_pull {R : H →* End F V} {b : Spheres F L}
    (he : HasEigen R b c) : HasEigen (R.comp u.toMonoidHom) (pullSphere u h b) c := by
  obtain ⟨x,hx,hk,hb⟩ := he
  exact ⟨x,hx,(fixed_on_image u h R x).mpr hk,(evaluate_pull u h b hk).trans hb⟩

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TraceMatchingOnInvariantLinesUnderTheGroupIdentification
section


/-! # Invariance of the spherical trace under a change of local group -/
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

theorem trace_pull {R : H →* End F V} (b : Spheres F L)
    (hl : SphericalLine.oneLine R L) (hx : Parabolic.HasFixed (R.comp L.subtype)) :
    sphericalTrace (R.comp u.toMonoidHom) (pullSphere u h b) = sphericalTrace R b :=
  trace_on_unique_line (fixed_one_line u h hl)
    (eigen_pull u h (eigen_of_trace (fixed_rank hl hx) rfl))

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.ElementarySymmetricSumsAfterReindexingAndExtendingScalars
section


/-! # All label orders and scalar copies give the same elementary symmetric values -/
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

omit [LinearOrder ι] in
theorem elementary_reindex {A : Type*} [CommRing A] (f : A →+* F)
    (a : Fin (Fintype.card ι) → A) (j : ℕ) :
    (Finset.univ.val.map (fun i : ι ↦ f (a (Fintype.equivFin ι i)))).esymm j =
      f ((Finset.univ.val.map a).esymm j) := by
  let e := Fintype.equivFin ι
  have ht : (Finset.univ : Finset ι).val.map e = (Finset.univ : Finset (Fin (Fintype.card ι))).val :=
    congrArg Finset.val (Finset.univ_map_equiv_to_embedding e)
  have he : (Finset.univ.val.map (fun i : ι ↦ f (a (Fintype.equivFin ι i)))) =
      Finset.univ.val.map (fun i ↦ f (a i)) := by
    change Finset.univ.val.map ((fun i ↦ f (a i)) ∘ e) = _
    rw [← Multiset.map_map,ht]
  rw [he,Finset.esymm_map_val,Finset.esymm_map_val,map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ (map_prod f a i).symm)

end BUFM.Isobaric.Chamber

end
end


-- Positive.LastElementaryValueAndTheSignedConstantTerm
section


/-! # The top elementary value is the signed constant coefficient -/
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

theorem last_elementary {A : Type*} [CommRing A] {n : ℕ} (a : Fin n → A) :
    (Finset.univ.val.map a).esymm n =
      (-1 : A)^n * (diagonal a).charpoly.coeff 0 := by
  have hd := Matrix.det_eq_sign_charpoly_coeff (diagonal a)
  rw [Fintype.card_fin] at hd
  rw [← hd,det_diagonal,Finset.esymm_map_val]
  have he : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [he,Finset.sum_singleton]

end BUFM.Isobaric.Chamber

end
end


-- Positive.InversionForSymmetricPolynomialsFromTheMinusculeOperators
section


/-! # One symmetric transform for every realization of the minuscule eigenvalues -/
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

theorem test_on_diagonal {A : Type*} [CommRing A] (f : A →+* F)
    (P : Panel.Place.{u}) (w : Fˣ)
    {p : MvPolynomial (Fin (Fintype.card ι)) A} (hp : p.IsSymmetric) :
    ∃ b : Spheres F (P.hyp ι), ∀ {V : Type u} [AddCommGroup V] [Module F V]
      (r : GL ι P.F →* End F V) (a : Fin (Fintype.card ι) → A),
      diagonalTest P w (fun i : ι ↦ f (a (Fintype.equivFin ι i))) r →
        HasEigen r b (f (MvPolynomial.eval a p)) := by
  obtain ⟨b,hb⟩ := symmetric_on_vectors f (normalizedSphere (ι:=ι) P w) hp
  refine ⟨b,?_⟩
  intro V _ _ r a h
  obtain ⟨x,hx,hk,he⟩ := h.normalized
  refine ⟨x,hx,hk,hb r x hk a (fun i ↦ ?_)⟩
  rw [he,elementary_reindex]

end BUFM.Isobaric.Chamber

end
end


-- Positive.TheSingleCosetAtTheFullMinusculeStep
section


/-! # A full diagonal step is central and its Hecke action is translation -/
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

def oneRepresentative {G : Type u} [Group G] (K : Subgroup G) (s : G)
    (h : ∀ g : G, Commute s g) : OrdinaryReps K s (ULift.{u} Unit) where
  c _ := 1
  cover g := ⟨default,g,by rw [Subgroup.coe_one,one_mul,(h g.val).eq]⟩
  unique _ _ _ _ := Subsingleton.elim _ _

theorem top_step_central (P : Panel.Place.{u}) (g : GL ι P.F) :
    Commute (step P Finset.univ) g := by
  apply Units.ext
  ext i j
  rw [Units.val_mul,Units.val_mul,step,Panel.Place.torus_matrix,diagonal_mul,mul_diagonal]
  simp only [vector,Finset.mem_univ,if_true]
  exact mul_comm _ _

theorem single_translation {G : Type u} [Group G] {K : Subgroup G} {s : G}
    (h : ∀ g : G, Commute s g) {r : G →* End F V}
    {x : V} (hx : x ∈ FixSpace (r.comp K.subtype)) :
    evaluate r K x (doubleCoset F (oneRepresentative K s h)).val = r s x := by
  change act r (doubleCoset F _).val x = _
  rw [doubleCoset_action _ hx,Fintype.sum_unique,OrdinaryReps.line]
  simp [oneRepresentative]

end BUFM.Isobaric.Chamber

end
end


-- Positive.TopElementaryEigenvalueForTheCentralTranslation
section


/-! # The full step acts by the top elementary symmetric value -/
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

theorem diagonalTest.top_step [Nonempty ι] (h : diagonalTest P w z r) :
    ∃ x : V, x ≠ 0 ∧ x ∈ FixSpace (r.comp (P.hyp ι).subtype) ∧
      r (step P Finset.univ) x =
        (Finset.univ.val.map z).esymm (Fintype.card ι) • x := by
  obtain ⟨x,hx,hk,he⟩ := h
  refine ⟨x,hx,hk,?_⟩
  obtain ⟨D,X,_,T,hT⟩ := he _ Fintype.card_pos le_rfl
  let D₀ : Places ι (Fintype.card ι) := ⟨Finset.univ,
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _,Finset.card_univ⟩⟩
  let R := oneRepresentative (P.hyp ι) (step P Finset.univ) (top_step_central P)
  rw [← single_translation (top_step_central P) (r:=r) (K:=P.hyp ι) (x:=x) hk,
    switch_representatives (D:=D₀) R T (r:=r) (x:=x) hk,hT]
  simp only [sphericalValues,Nat.sub_self,mul_zero,pow_zero,one_mul]

end BUFM.Isobaric.Chamber

end
end


-- Positive.RecoveringTheInverseScalarByGroupTranslation
section


/-! # Using the inverse translation without a choice of basis -/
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

theorem undo_translation {G : Type u} [Group G] {r : G →* End F V}
    {s : G} {x : V} (hx : x ≠ 0) {a b : F} (h : r s x = (a * b) • x) :
    a • r s⁻¹ x = b⁻¹ • x := by
  have he : x = b • (a • r s⁻¹ x) := by
    calc
      x = r s⁻¹ (r s x) := by
        rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
        rfl
      _ = _ := by rw [h,map_smul,mul_comm a b,MulAction.mul_smul]
  have hb : b ≠ 0 := by
    intro hb
    rw [hb,zero_smul] at he
    exact hx he
  exact (inv_smul_smul₀ hb (a • r s⁻¹ x)).symm.trans
    (congrArg (fun u : V ↦ b⁻¹ • u) he.symm)

end BUFM.Isobaric.Chamber

end
end


-- Positive.OneSphericalFunctionGivingTheReciprocalOfTheConstantCoefficient
section




/-! # The inverse determinant test on every unramified principal series -/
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

theorem inverse_constant_test [Nonempty ι] {A : Type*} [Field A] (f : A →+* F)
    (P : Panel.Place.{u}) (w : Fˣ) :
    ∃ b : Spheres F (P.hyp ι), ∀ {V : Type u} [AddCommGroup V] [Module F V]
      (r : GL ι P.F →* End F V) (a : Fin (Fintype.card ι) → A),
      diagonalTest P w (fun i : ι ↦ f (a (Fintype.equivFin ι i))) r →
        HasEigen r b (f (((diagonal a).charpoly.coeff 0)⁻¹)) := by
  let s := step P (Finset.univ : Finset ι)
  let h : ∀ g, Commute s⁻¹ g := fun g ↦ (top_step_central P g).inv_left
  let c := f ((-1 : A)^Fintype.card ι)
  refine ⟨c • doubleCoset F (oneRepresentative (P.hyp ι) s⁻¹ h),?_⟩
  intro V _ _ r a ha
  obtain ⟨x,hx,hk,he⟩ := ha.top_step
  refine ⟨x,hx,hk,?_⟩
  rw [elementary_reindex,last_elementary,map_mul] at he
  change evaluate r (P.hyp ι) x (c • (doubleCoset F _).val) = _
  rw [map_smul,single_translation _ hk,map_inv₀]
  exact undo_translation (r:=r) hx he

end BUFM.Isobaric.Chamber

end
end


-- Positive.ProductsOfTraceValuesOnTheSameSphericalLine
section



/-! # Multiplication of traces as an eigenvalue identity on a line -/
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
theorem eigen_of_two_traces {a b : Spheres F K} {c d : F}
    (h : finrank F (FixSpace (r.comp K.subtype)) = 1)
    (ha : sphericalTrace r a = c) (hb : sphericalTrace r b = d) :
    HasEigen r (multiplySphere a b) (c * d) := by
  obtain ⟨x,hx,hk,he⟩ := eigen_of_trace h ha
  refine ⟨x,hx,hk,product_on_vector (r:=r) hk he ?_⟩
  rw [← hb]
  exact congrArg Subtype.val (LinearMap.congr_fun (on_line h (onFixed r b)) ⟨x,hk⟩)

end BUFM.Jacquet.CosetSpace

end
end
