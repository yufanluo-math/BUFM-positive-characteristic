import CoreBatch10284
import CoreBatch00737
import BUFM.AbsoluteCyclotomy


-- Positive.ConjugateSection
section


/-! # Compatible representatives for a conjugate pair in the inducing orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

/-- The action of a regular abelian quotient on the embeddings.
The element c is a lift of complex conjugation of order two. -/
structure Orbit (σ : G →* Equiv.Perm ι) (c : G) (o : ι) : Prop where
  transitive : ∀ i, ∃ g, σ g o = i
  free : ∀ g, σ g o = o → σ g = 1
  commute : ∀ g h, σ g * σ h = σ h * σ g
  square : c * c = 1
  moved : σ c o ≠ o

structure Section (σ : G →* Equiv.Perm ι) (c : G) (o : ι) where
  orbit : Orbit σ c o
  rep : ι → G
  above : ∀ i, σ (rep i) o = i
  conjugate : ∀ i, rep (σ c i) = rep i * c

namespace Orbit
variable (Q : Orbit σ c o)

omit [Fintype ι]
include Q
section
omit [LinearOrder ι]

theorem swap (g : G) (i : ι) : σ g (σ c i) = σ c (σ g i) :=
  DFunLike.congr_fun (Q.commute g c) i

theorem twice (i : ι) : σ c (σ c i) = i := by
  change (σ c * σ c) i = i
  rw [← map_mul,Q.square,map_one]
  rfl

theorem different (i : ι) : σ c i ≠ i := by
  obtain ⟨g,rfl⟩ := Q.transitive i
  rw [← Q.swap g]
  exact (σ g).injective.ne Q.moved

end

theorem exists_section : Nonempty (Section σ c o) := by
  choose f hf using Q.transitive
  let t := fun i ↦ if i < σ c i then f i else f (σ c i) * c
  refine ⟨Q,t,?_,?_⟩
  · intro i
    unfold t
    split
    · exact hf i
    · rw [map_mul,Equiv.Perm.mul_apply,Q.swap,hf,Q.twice]
  intro i
  simp only [t,Q.twice]
  rcases lt_or_gt_of_ne (Q.different i) with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),mul_assoc,Q.square,mul_one]
  · rw [if_neg (not_lt.mpr h.le),if_pos h]

end Orbit

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducingCocycle
section


/-! # The cocycle of a section and conjugate self-duality -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

omit [Fintype ι] [LinearOrder ι]

def shift (g : G) (i : ι) : σ.ker :=
  ⟨(s.rep (σ g i))⁻¹ * g * s.rep i, by
    apply MonoidHom.mem_ker.mpr
    apply s.orbit.free
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      s.above]
    exact (σ (s.rep (σ g i))).symm_apply_eq.mpr (s.above _).symm⟩

theorem shift_id (i : ι) : s.shift 1 i = 1 := by
  apply Subtype.ext
  change (s.rep (σ 1 i))⁻¹ * 1 * s.rep i = 1
  rw [map_one,Equiv.Perm.one_apply,mul_one,inv_mul_cancel]

theorem shift_mul (g h : G) (i : ι) :
    s.shift (g*h) i = s.shift g (σ h i) * s.shift h i := by
  apply Subtype.ext
  simp only [shift,map_mul,Equiv.Perm.mul_apply,Subgroup.coe_mul]
  group

theorem shift_pair (g : G) (i : ι) :
    (s.shift g (σ c i)).val = c⁻¹ * (s.shift g i).val * c := by
  simp only [shift,s.orbit.swap,s.conjugate,_root_.mul_inv_rev,mul_assoc]

theorem shift_scalar (χ : G →* kˣ) (g : G) (i : ι) :
    χ (s.rep (σ g i)) * χ (s.shift g i).val = χ g * χ (s.rep i) := by
  rw [← map_mul]
  simp only [shift,← mul_assoc,mul_inv_cancel,one_mul,map_mul]

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CosetColumns
section


/-! # Weighted permutation matrices for induction and its pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

def columns (e : Equiv.Perm ι) (a : ι → kˣ) : Matrix ι ι k :=
  Matrix.of fun i j ↦ if i = e j then (a j).val else 0

variable (e f : Equiv.Perm ι) (a b : ι → kˣ) (M : Matrix ι ι k)

theorem right (i j : ι) : (M * columns e a) i j = M i (e j) * (a j).val := by
  simp [Matrix.mul_apply,columns]

theorem left (i j : ι) : ((columns e a)ᵀ * M) i j = (a i).val * M (e i) j := by
  simp [Matrix.mul_apply,columns]

theorem prod : columns e a * columns f b = columns (e*f) (fun j ↦ a (f j) * b j) := by
  ext i j
  rw [right]
  simp only [columns,of_apply,Equiv.Perm.mul_apply,Units.val_mul]
  split <;> simp

omit [Fintype ι] in
theorem id_cols : columns (1 : Equiv.Perm ι) (fun _ ↦ (1 : kˣ)) = 1 := by
  ext i j
  simp [columns,Matrix.one_apply]

def basisChange : GL ι k where
  val := columns e a
  inv := columns e⁻¹ fun j ↦ (a (e⁻¹ j))⁻¹
  val_inv := by
    rw [prod]
    simp only [mul_inv_cancel,id_cols]
  inv_val := by
    rw [prod]
    simp only [inv_mul_cancel,Equiv.Perm.inv_apply_self,id_cols]

omit [Fintype ι] in
theorem detects (h : columns e a = columns f b) : e = f := by
  ext i
  by_contra hn
  have he := congrArg (fun m : Matrix ι ι k ↦ m (e i) i) h
  simp [columns,hn,Units.ne_zero] at he

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducedMatrices
section


/-! # Induction in the compatible coset basis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

def action (η : σ.ker →* kˣ) : G →* Matrix ι ι k where
  toFun g := columns (σ g) (fun i ↦ η (s.shift g i))
  map_one' := by simp only [map_one,s.shift_id,id_cols]
  map_mul' g h := by simp only [map_mul,s.shift_mul,prod]

abbrev induce (η : σ.ker →* kˣ) : G →* GL ι k := (s.action η).toHomUnits

theorem col (η : σ.ker →* kˣ) (g : G) :
    (s.induce η g).val = columns (σ g) (fun i ↦ η (s.shift g i)) := rfl

theorem same_perm {x y : G} (h : s.induce η x = s.induce η y) : σ x = σ y :=
  detects _ _ _ _ (congrArg Units.val h)

theorem diagonal_at (η : σ.ker →* kˣ) (g : σ.ker) :
    (s.induce η g.val).val = diagonal (fun i ↦ (η (s.shift g.val i)).val) := by
  rw [col,MonoidHom.mem_ker.mp g.property]
  ext i j
  by_cases h : i = j
  · subst j
    simp [columns]
  · simp [columns,h,Matrix.diagonal_apply_ne _ h]

theorem single_entry (η : σ.ker →* kˣ) (g : G) (i : ι) :
    (s.induce η g).val (σ g i) i ≠ 0 := by
  rw [col]
  simp [columns]

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducedContinuity
section


/-! # Local constancy of finite induction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

open Filter
variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [Fintype ι] [LinearOrder ι] in
theorem cont_shift (hσ : IsLocallyConstant σ) (i : ι) :
    Continuous fun g ↦ s.shift g i := by
  have h : Continuous fun g ↦ s.rep (σ g i) :=
    (hσ.comp (fun p ↦ s.rep (p i))).continuous
  exact ((h.inv.mul continuous_id).mul continuous_const).subtype_mk _

theorem locally (hσ : IsLocallyConstant σ) (hη : IsLocallyConstant η) :
    IsLocallyConstant (s.induce η) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [hσ.eventually_eq g,eventually_all.mpr fun i : ι ↦
    (hη.comp_continuous (s.cont_shift hσ i)).eventually_eq g] with y hy he
  apply Units.ext
  rw [col,col,hy]
  exact congrArg (columns (σ g)) (funext he)

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducingSigns
section


/-! # The alternating form in the inducing basis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

open Isometries

def pairing (χ : G →* kˣ) : GL ι k := basisChange (σ c) (fun i ↦ χ (s.rep i))

theorem skew (hc : χ c = -1) :
    (s.pairing χ).valᵀ = -(s.pairing χ).val := by
  ext i j
  change (columns (σ c) (fun i ↦ χ (s.rep i))) j i =
    -(columns (σ c) (fun i ↦ χ (s.rep i))) i j
  by_cases he : j = σ c i
  · subst j
    simp [columns,s.orbit.twice,s.conjugate,map_mul,hc]
  · have hi : i ≠ σ c j := fun h ↦ he (by rw [h,s.orbit.twice])
    simp [columns,he,hi]

theorem alternating (hc : χ c = -1)
    (h : ∀ x y : σ.ker, y.val = c⁻¹ * x.val * c → η x * η y = χ x.val) :
    Alternating (s.induce η) (s.pairing χ) χ := by
  refine ⟨s.skew hc,?_⟩
  intro g
  ext i j
  unfold pull
  rw [s.col,right,left,Matrix.smul_apply,smul_eq_mul]
  change (η (s.shift g i)).val *
    (columns (σ c) (fun l ↦ χ (s.rep l))) (σ g i) (σ g j) *
      (η (s.shift g j)).val =
    (χ g).val * (columns (σ c) (fun l ↦ χ (s.rep l))) i j
  simp only [columns,of_apply,← s.orbit.swap,(σ g).injective.eq_iff]
  by_cases he : i = σ c j
  · subst i
    simp only [if_true]
    rw [mul_comm,← mul_assoc,mul_comm _ (χ _).val,← Units.val_mul,← Units.val_mul,
      ← Units.val_mul,h _ _ (s.shift_pair g j),s.shift_scalar]
  · simp [he]

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TwoRamifiedPrimes
section


/-! # Detection on a split prime and its complex conjugate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

/-- Inertia at a split prime where the inducing character is nonquadratic.
All other conjugates outside this pair are unramified. -/
structure SplitTest (c : G) (η : σ.ker →* kˣ) (u : σ.ker) : Prop where
  nonquadratic : η u * η u ≠ 1
  support : ∀ (g : G) (x : σ.ker), x.val = g⁻¹ * u.val * g →
    η x ≠ 1 → σ g = 1 ∨ σ g = σ c

namespace Section
variable (s : Section σ c o)
omit [Fintype ι] [LinearOrder ι]

def test (u : σ.ker) (i : ι) : σ.ker :=
  ⟨s.rep i * u.val * (s.rep i)⁻¹,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp u.property,mul_one,mul_inv_cancel])⟩

theorem at_test (u : σ.ker) (i j : ι) :
    (s.shift (s.test u i).val j).val =
      ((s.rep i)⁻¹ * s.rep j)⁻¹ * u.val * ((s.rep i)⁻¹ * s.rep j) := by
  change ((s.rep (σ (s.test u i).val j))⁻¹ * _ * _) = _
  rw [MonoidHom.mem_ker.mp (s.test u i).property,Equiv.Perm.one_apply]
  simp only [test,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem own (u : σ.ker) (i : ι) : s.shift (s.test u i).val i = u := by
  apply Subtype.ext
  rw [s.at_test,inv_mul_cancel,inv_one,one_mul,mul_one]

theorem near {u : σ.ker} (h : SplitTest c η u) (i j : ι)
    (ht : η (s.shift (s.test u i).val j) ≠ 1) : j = i ∨ j = σ c i := by
  have hs := h.support _ _ (s.at_test u i j) ht
  have e : j = σ (s.rep i) (σ ((s.rep i)⁻¹ * s.rep j) o) := by
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left,s.above]
  rcases hs with hh|hh
  · left
    rwa [hh,Equiv.Perm.one_apply,s.above] at e
  · right
    rwa [hh,s.orbit.swap,s.above] at e

theorem unequal {u : σ.ker} (h : SplitTest c η u) (hu : χ u.val = 1)
    (hd : ∀ x y : σ.ker, y.val = c⁻¹ * x.val * c → η x * η y = χ x.val)
    (i j : ι) (hne : i ≠ j) :
    η (s.shift (s.test u i).val i) ≠ η (s.shift (s.test u i).val j) := by
  rw [s.own]
  intro he
  have ht : η (s.shift (s.test u i).val j) ≠ 1 := by
    rw [← he]
    exact fun hz ↦ h.nonquadratic (by rw [hz,one_mul])
  have hj := (s.near h i j ht).resolve_left (Ne.symm hne)
  subst j
  have hl := hd _ _ (s.shift_pair (s.test u i).val i)
  rw [s.own,← he,hu] at hl
  exact h.nonquadratic hl

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducedOnKernel
section




/-! # Absolute irreducibility on the cyclotomic kernel from the split test -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Section
variable (s : Section σ c o)

open DiagonalOrbit
variable {P : Subgroup G}

theorem moves (η : σ.ker →* kˣ) (hp : ∀ i, ∃ g ∈ P, σ g o = i) :
    Connects (s.induce η ∘ P.subtype) := by
  intro i j
  obtain ⟨x,hx,hi⟩ := hp i
  obtain ⟨y,hy,hj⟩ := hp j
  have he : σ (y*x⁻¹) i = j := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← hi,Equiv.Perm.inv_apply_self,hj]
  refine ⟨⟨y*x⁻¹,P.mul_mem hy (P.inv_mem hx)⟩,?_⟩
  rw [← he]
  exact s.single_entry η (y*x⁻¹) i

theorem separate [P.Normal] {u : σ.ker} (h : SplitTest c η u) (hu : χ u.val = 1)
    (hd : ∀ x y : σ.ker, y.val = c⁻¹ * x.val * c → η x * η y = χ x.val)
    (hi : u.val ∈ P) : Separates (s.induce η ∘ P.subtype) := by
  intro i j hne
  have ht : (s.test u i).val ∈ P := Subgroup.Normal.conj_mem inferInstance u.val hi (s.rep i)
  refine ⟨⟨_,ht⟩,_,s.diagonal_at η (s.test u i),?_⟩
  exact fun he ↦ s.unequal h hu hd i j hne (Units.ext he)

end Section

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclicRestriction
section


/-! # The restricted orbit and the inducing subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable {H : Type u} [Group H] {j : H →* G} {d : H}
    {s : Section σ c o} {t : Section (σ.comp j) d o}

def under (σ : G →* Equiv.Perm ι) (j : H →* G) : (σ.comp j).ker →* σ.ker :=
  j.restrict _ |>.codRestrict σ.ker (fun x ↦ x.property)

omit [Fintype ι] [LinearOrder ι] in
theorem Orbit.restrict (Q : Orbit σ c o) (hd : d*d = 1) (he : j d = c)
    (h : ∀ g, ∃ y, σ (j y) = σ g) : Orbit (σ.comp j) d o := by
  refine ⟨?_,fun g hg ↦ Q.free (j g) hg,fun g g' ↦ Q.commute (j g) (j g'),hd,?_⟩
  · intro i
    obtain ⟨g,hg⟩ := Q.transitive i
    obtain ⟨x,hx⟩ := h g
    exact ⟨x,by rw [MonoidHom.comp_apply,hx,hg]⟩
  · rw [MonoidHom.comp_apply,he]
    exact Q.moved

theorem Section.range (h : ∀ g, ∃ y, s.induce η (j y) = s.induce η g) :
    (σ.comp j).range = σ.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨j x,rfl⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨y,hy⟩ := h g
  exact ⟨y,s.same_perm hy⟩

def adjust (s : Section σ c o) (t : Section (σ.comp j) d o) (i : ι) : σ.ker :=
  ⟨(s.rep i)⁻¹ * j (t.rep i),MonoidHom.mem_ker.mpr (s.orbit.free _ (by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← MonoidHom.comp_apply,t.above]
    exact (σ (s.rep i)).symm_apply_eq.mpr (s.above i).symm))⟩

omit [Fintype ι] [LinearOrder ι] in
theorem cocycles (g : H) (i : ι) : s.shift (j g) i * adjust s t i =
    adjust s t (σ (j g) i) * under σ j (t.shift g i) := by
  apply Subtype.ext
  change (s.shift (j g) i).val * (adjust s t i).val =
    (adjust s t (σ (j g) i)).val * j (t.shift g i).val
  simp only [Section.shift,adjust,map_mul,map_inv,MonoidHom.comp_apply]
  group

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RestrictionBasis
section


/-! # The intertwiner after changing the totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

variable {H : Type u} [Group H] {j : H →* G} {d : H}
    {s : Section σ c o} {t : Section (σ.comp j) d o}

def change (s : Section σ c o) (t : Section (σ.comp j) d o) (η : σ.ker →* kˣ) :
    GL ι k := basisChange 1 fun i ↦ η (adjust s t i)

theorem intertwine (s : Section σ c o) (t : Section (σ.comp j) d o) (η : σ.ker →* kˣ) (g : H) :
    (s.induce η (j g)).val * (change s t η).val =
      (change s t η).val * (t.induce (η.comp (under σ j)) g).val := by
  rw [s.col,t.col]
  change _ * columns 1 (fun i ↦ η (adjust s t i)) =
    columns 1 (fun i ↦ η (adjust s t i)) * _
  simp only [prod,mul_one,one_mul,Equiv.Perm.one_apply,MonoidHom.comp_apply]
  apply congrArg (columns (σ (j g)))
  funext i
  rw [← map_mul,← map_mul,cocycles]


end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AlgebraicInducer
section




/-! # Cyclic CM induction from a regular algebraic character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

abbrev red (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [CharP k ℓ] : ℤ_[ℓ]ˣ →* kˣ :=
  (Units.map (ZMod.castHom (show ℓ ∣ ℓ^1 by simp) k).toMonoidHom).comp
    (Units.map (toZModPow 1).toMonoidHom)

abbrev normPower (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (K : Type u) [Field K] :=
  (powerCharacter n).comp (epsilon K ℓ)

/-- The quotient cuts out a cyclic CM extension. The inducing character
has local exponents 0 through n-1 on the conjugate factors at every
place over ℓ, where the extension splits. -/
structure Algebraic (σ : GK K →* Equiv.Perm ι) (c : GK K) (o : ι) (θ : σ.ker →* ℤ_[ℓ]ˣ) :
    Prop where
  cyc : IsCyclic σ.range
  openKer : IsLocallyConstant σ
  infinity : ∃ φ, RealLift φ c
  cm : ∀ (φ : K →+* ℂ) (x : GK K), RealLift φ x → σ x = σ c
  cont : Continuous ((Units.coeHom ℤ_[ℓ]).comp θ)
  finite : ∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
    ∀ l, Above l v → ∀ x : σ.ker, InertiaAt l x.val → θ x = 1
  dual : ∀ x y : σ.ker, y.val = c⁻¹ * x.val * c →
    θ x * θ y = normPower ℓ (Fintype.card ι) K x.val
  split : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v → ∀ g ∈ decomp l, σ g = 1
  powers : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v →
    ∃ a : ι ≃ Fin (Fintype.card ι), ∀ (g : GK K) (x : σ.ker), InertiaAt l x.val →
      ∀ y : σ.ker, y.val = g⁻¹ * x.val * g →
        θ y = (epsilon K ℓ x.val)⁻¹ ^ (a (σ g o)).val

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ReducedInducer
section


/-! # Reduction of the polarization on the inducing character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

abbrev reduceChar (k : Type u) [Field k] [CharP k ℓ] (θ : σ.ker →* ℤ_[ℓ]ˣ) :=
  (red ℓ k).comp θ

variable (a : Algebraic σ c o θ)
omit [NumberField K] [LinearOrder ι] [Finite k]
include a

theorem Algebraic.reduced : IsLocallyConstant (reduceChar k θ) := by
  have h := Primes.finite_levels a.cont 1
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [h.eventually_eq x] with y hy
  apply Units.ext
  exact congrArg (ZMod.castHom (show ℓ ∣ ℓ^1 by simp) k) hy

theorem Algebraic.paired (x y : σ.ker) (he : y.val = c⁻¹ * x.val * c) :
    reduceChar k θ x * reduceChar k θ y =
      oddMultiplier ℓ (Fintype.card ι) K k x.val := by
  change red ℓ k (θ x) * red ℓ k (θ y) = _
  rw [← map_mul,a.dual x y he]
  change red ℓ k ((epsilon K ℓ x.val) ^ ((1:ℤ) - Fintype.card ι)) = _
  rw [map_zpow]
  rfl

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducerOver
section


/-! # The infinity type and ramification of the restricted character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

omit [LinearOrder ι] in
theorem Algebraic.over (a : Algebraic σ c o θ) (V : FieldView K L)
    (hd : ∃ ψ, RealLift ψ d) (he : V.emb d = c)
    (hr : (σ.comp V.emb).range = σ.range) :
    Algebraic (σ.comp V.emb) d o (θ.comp (under σ V.emb)) := by
  refine ⟨?_,a.openKer.comp_continuous V.continuous,hd,?_,?_,?_,?_,?_,?_⟩
  · rw [hr]
    exact a.cyc
  · intro ψ g hg
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,he]
    exact a.cm _ _ (V.descends_real hg)
  · have hc : Continuous (under σ V.emb) :=
      (V.continuous.comp continuous_subtype_val).subtype_mk _
    exact a.cont.comp hc
  · obtain ⟨B,hB,hf⟩ := a.finite
    refine ⟨B,hB,?_⟩
    intro v hv l hl x hx
    exact hf (Reduction.below K v) (by rwa [RationalSet.same]) _ (V.above_below hl)
      (under σ V.emb x) (V.inert_down hx)
  · intro x y h
    have hi : (under σ V.emb y).val = c⁻¹ * (under σ V.emb x).val * c := by
      change V.emb y.val = c⁻¹ * V.emb x.val * c
      rw [h,map_mul,map_mul,map_inv,he]
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,a.dual _ _ hi]
    change powerCharacter _ (epsilon K ℓ (V.emb x.val)) = _
    rw [V.cyclotomic]
    rfl
  · intro v hv l hl g hg
    exact a.split (Reduction.below K v) (by rwa [RationalSet.same]) _ (V.above_below hl)
      _ (V.decomp_down hg)
  intro v hv l hl
  obtain ⟨b,hb⟩ := a.powers (Reduction.below K v) (by rwa [RationalSet.same]) _ (V.above_below hl)
  refine ⟨b,?_⟩
  intro g x hx y hy
  have hi : (under σ V.emb y).val =
      (V.emb g)⁻¹ * (under σ V.emb x).val * V.emb g := by
    change V.emb y.val = (V.emb g)⁻¹ * V.emb x.val * V.emb g
    rw [hy,map_mul,map_mul,map_inv]
  rw [MonoidHom.comp_apply,hb _ _ (V.inert_down hx) _ hi]
  change (epsilon K ℓ (V.emb x.val))⁻¹ ^ _ = _
  rw [V.cyclotomic]
  rfl

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclicRecognition
section



/-! # The residual consequence of cyclic automorphic induction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}

/-- Ordinary recognition for a cyclic monomial representation. This
comparison uses automorphic induction together with the rank-one
algebraic character correspondence and ordinarity. See BLGGT, §3.1,
pp. 547--550. It is a hypothesis in this file. -/
def Recognition (R : RealParameters.{u}) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι k : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    (s : Section σ c o), RealBase K → 2 < ℓ → Even (Fintype.card ι) →
    Algebraic σ c o θ → CyclotomicSimple ℓ (s.induce (reduceChar k θ)) →
      R.residual (ℓ := ℓ) (s.induce (reduceChar k θ))

variable {R : RealParameters.{u}} {s : Section σ c o}

omit [NumberField K] [NumberField L] [Finite k] in
theorem Section.preserves (h : SameValues ℓ (s.induce (reduceChar k θ)) V) :
    ∀ g, ∃ y, σ (V.emb y) = σ g := by
  intro g
  obtain ⟨y,hy,_⟩ := h g
  exact ⟨y,s.same_perm hy⟩

omit [NumberField K] [NumberField L] [Finite k] in
theorem rebased (t : Section (σ.comp V.emb) d o)
    (hs : CyclotomicSimple ℓ (s.induce (reduceChar k θ)))
    (h : SameValues ℓ (s.induce (reduceChar k θ)) V) :
    CyclotomicSimple ℓ (t.induce (reduceChar k (θ.comp (under σ V.emb)))) := by
  let P := change s t (reduceChar k θ)
  refine change_cyclotomic P⁻¹ ?_ (h.simple hs)
  intro x
  have hi : s.induce (reduceChar k θ) (V.emb x) * P =
      P * t.induce (reduceChar k (θ.comp (under σ V.emb))) x :=
    Units.ext (intertwine s t (reduceChar k θ) x)
  have he := congrArg (fun z ↦ P⁻¹ * z * P⁻¹) hi
  simp only [← mul_assoc,inv_mul_cancel,mul_inv_cancel,one_mul] at he
  rw [mul_assoc,mul_inv_cancel,mul_one] at he
  exact congrArg Units.val he.symm

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InducedIntegralLattice
section


/-! # The monomial lattice over the valuation ring before reduction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction
namespace Integral
variable {G ι : Type u} [Group G] [Fintype ι] [LinearOrder ι]
    {σ : G →* Equiv.Perm ι} {c : G} {o : ι}
    {R : Type v} [CommRing R] {η : σ.ker →* Rˣ} {χ : G →* Rˣ}

def columns (e : Equiv.Perm ι) (a : ι → Rˣ) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if i = e j then (a j).val else 0

variable (e f : Equiv.Perm ι) (a b : ι → Rˣ) (M : Matrix ι ι R)

theorem right (i j : ι) : (M * columns e a) i j = M i (e j) * (a j).val := by
  simp [Matrix.mul_apply,columns]

theorem left (i j : ι) : ((columns e a)ᵀ * M) i j = (a i).val * M (e i) j := by
  simp [Matrix.mul_apply,columns]

theorem prod : columns e a * columns f b = columns (e*f) (fun j ↦ a (f j) * b j) := by
  ext i j
  rw [right]
  simp only [columns,of_apply,Equiv.Perm.mul_apply,Units.val_mul]
  split <;> simp

omit [Fintype ι] in
theorem id_cols : columns (1 : Equiv.Perm ι) (fun _ ↦ (1 : Rˣ)) = 1 := by
  ext i j
  simp [columns,Matrix.one_apply]

def basisChange : GL ι R where
  val := columns e a
  inv := columns e⁻¹ fun j ↦ (a (e⁻¹ j))⁻¹
  val_inv := by
    rw [prod]
    simp only [mul_inv_cancel,id_cols]
  inv_val := by
    rw [prod]
    simp only [inv_mul_cancel,Equiv.Perm.inv_apply_self,id_cols]


variable (s : Section σ c o)

def action (η : σ.ker →* Rˣ) : G →* Matrix ι ι R where
  toFun g := columns (σ g) (fun i ↦ η (s.shift g i))
  map_one' := by simp only [map_one,s.shift_id,id_cols]
  map_mul' g h := by simp only [map_mul,s.shift_mul,prod]

abbrev induce (η : σ.ker →* Rˣ) : G →* GL ι R := (action s η).toHomUnits

theorem col (η : σ.ker →* Rˣ) (g : G) :
    (induce s η g).val = columns (σ g) (fun i ↦ η (s.shift g i)) := rfl

theorem diagonal_at (η : σ.ker →* Rˣ) (g : σ.ker) :
    (induce s η g.val).val = Matrix.diagonal (fun i ↦ (η (s.shift g.val i)).val) := by
  rw [col,MonoidHom.mem_ker.mp g.property]
  ext i j
  by_cases h : i = j
  · subst j
    simp [columns]
  · simp [columns,h,Matrix.diagonal_apply_ne _ h]


end Integral

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.IntegralInductionSign
section


/-! # Integral alternating form and the sign of the multiplier -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction
namespace Integral
variable {G ι : Type u} [Group G] [Fintype ι] [LinearOrder ι]
    {σ : G →* Equiv.Perm ι} {c : G} {o : ι}
    {R : Type v} [CommRing R] {η : σ.ker →* Rˣ} {χ : G →* Rˣ}

variable (s : Section σ c o)
omit [Fintype ι] [LinearOrder ι] in
theorem shift_scalar (χ : G →* Rˣ) (g : G) (i : ι) :
    χ (s.rep (σ g i)) * χ (s.shift g i).val = χ g * χ (s.rep i) := by
  rw [← map_mul]
  simp only [Section.shift,← mul_assoc,mul_inv_cancel,one_mul,map_mul]

def pairing (χ : G →* Rˣ) : GL ι R := basisChange (σ c) (fun i ↦ χ (s.rep i))

theorem skew (hc : χ c = -1) :
    (pairing s χ).valᵀ = -(pairing s χ).val := by
  ext i j
  change (columns (σ c) (fun i ↦ χ (s.rep i))) j i =
    -(columns (σ c) (fun i ↦ χ (s.rep i))) i j
  by_cases he : j = σ c i
  · subst j
    simp [columns,s.orbit.twice,s.conjugate,map_mul,hc]
  · have hi : i ≠ σ c j := fun h ↦ he (by rw [h,s.orbit.twice])
    simp [columns,he,hi]

theorem alternating (hc : χ c = -1)
    (h : ∀ x y : σ.ker, y.val = c⁻¹ * x.val * c → η x * η y = χ x.val) :
    (pairing s χ).valᵀ = -(pairing s χ).val ∧
      ∀ g, (induce s η g).valᵀ * (pairing s χ).val * (induce s η g).val =
        (χ g).val • (pairing s χ).val := by
  refine ⟨skew s hc,?_⟩
  intro g
  ext i j
  rw [col s,right,left,Matrix.smul_apply,smul_eq_mul]
  change (η (s.shift g i)).val *
    (columns (σ c) (fun l ↦ χ (s.rep l))) (σ g i) (σ g j) *
      (η (s.shift g j)).val =
    (χ g).val * (columns (σ c) (fun l ↦ χ (s.rep l))) i j
  simp only [columns,of_apply,← s.orbit.swap,(σ g).injective.eq_iff]
  by_cases he : i = σ c j
  · subst i
    simp only [if_true]
    rw [mul_comm,← mul_assoc,mul_comm _ (χ _).val,← Units.val_mul,← Units.val_mul,
      ← Units.val_mul,h _ _ (s.shift_pair g j),shift_scalar s]
  · simp [he]

end Integral

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
