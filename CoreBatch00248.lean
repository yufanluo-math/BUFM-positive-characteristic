import CoreBatch00243
import CoreBatch00118
import CoreBatch00241
import CoreBatch00109
import CoreBatch00195
import BUFM.CyclicDescent
import BUFM.UniformizerCongruence
import CoreBatch00236
import CoreBatch00230


-- Positive.LocalFactor
section




/-! # A single place inside the auxiliary product -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

abbrev localGL (L : J → Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] (k : J) :=
  (Matrix ι ι (L k).F)ˣ

abbrev enter (L : J → Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] (k : J) :=
  MonoidHom.mulSingle (localGL L ι) k
abbrev project (L : J → Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] (k : J) :=
  Pi.evalMonoidHom (localGL L ι) k

theorem project_enter (x : localGL L ι k) : project L ι k (enter L ι k x) = x :=
  Pi.mulSingle_eq_same k x

theorem enter_monomial (x : Element ι) :
    enter L ι k ((L k).mono x) = monomials L (Pi.mulSingle k x) := by
  funext i
  change Pi.mulSingle (f:=localGL L ι) k ((L k).mono x) i = (L i).mono (Pi.mulSingle (f:=fun _ : J ↦ Element ι) k x i)
  by_cases he : i = k
  · subst i
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne he,Pi.mulSingle_eq_of_ne he,map_one]

omit [DecidableEq J] in
theorem initial_matrix (P : Place.{u}) (e : ι ≃o Fin n) (l : ℕ) :
    (P.mono (initialShift e l)).val =
      diagonal (fun i ↦ if (e i).val < l then P.π else 1) := by
  ext i a
  change P.mat (initialShift e l) i a = _
  by_cases h : a = i
  · subst a
    simp [Place.mat,initialShift,translation,diagonal_apply]
  simp [Place.mat,initialShift,translation,diagonal_apply,h,Ne.symm h]

omit [DecidableEq J] in
theorem shape_entry {s : ℕ → localGL L ι k} (h : Shape e (L k).π s)
    (hl : 0 < l) (hu : l ≤ n) : s l = (L k).mono (initialShift e l) := by
  obtain ⟨d,hd⟩ := h _ hl hu
  exact Units.ext (d.read.trans ((congrArg diagonal (funext hd)).trans
    (initial_matrix _ _ _).symm))


end BUFM.Control.Panel

end
end


-- Positive.KernelUpper
section



/-! # Upper representatives in the retained Iwahori kernel -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

theorem enter_upper (S : Levels P L ι)
    (small : TriangularLevel (L k).O N N) (a : N) :
    enter L ι k a.val ∈ kernelGroup S.χ := by
  obtain ⟨ha,hz,ho⟩ := (small.upper _).mp a.prop
  have hu : enter L ι k a.val ∈ S.U := by
    apply (S.membership _).mpr
    intro i
    rw [enter,MonoidHom.mulSingle_apply]
    by_cases h : i = k
    · subst i
      rw [Pi.mulSingle_eq_same]
      constructor
      · exact fun j ↦ ⟨1,ho _⟩
      intro j b
      by_cases hl : b < j
      · rw [hz _ _ hl];exact Place.layer_zero _ _
      rw [Alcove.depth,if_neg hl,Place.layer_plain]
      exact ha _ _
    rw [Pi.mulSingle_eq_of_ne h]
    exact Place.ordinary_one _
  apply kernel_mem (χ:=S.χ) ⟨_,hu⟩
  funext ⟨i,z⟩
  have hd : ((enter L ι k a.val) i).val z z = 1 := by
    rw [enter,MonoidHom.mulSingle_apply]
    by_cases h : i = k
    · subst i
      rw [Pi.mulSingle_eq_same,ho]
    rw [Pi.mulSingle_eq_of_ne h,Units.val_one,Matrix.one_apply_eq]
  rw [S.read _ _ _ 1 hd,map_one,map_one]
  rfl

omit [DecidableEq J] in
theorem integral_kernel (v : kernelGroup S.χ) (i z : ι) :
    (v.val k).val i z ∈ (L k).O := by
  rcases v with ⟨_,a,_,rfl⟩
  rw [← Place.layer_plain]
  exact Place.layer_mono (by unfold Alcove.depth;split <;> decide) ((Levels.entries a k).2 i z)

theorem upper_intersection (S : Levels P L ι)
    (small : TriangularLevel (L k).O N N) (large : FullUpper H)
    {x : localGL L ι k} (d : DiagonalForm x) (a b : N) (v : kernelGroup S.χ)
    (h : enter L ι k a.val * enter L ι k x = enter L ι k b.val * enter L ι k x * v.val) :
    ∃ w : N, a.val * x = b.val * x * w.val := by
  have eq := congrArg (project L ι k) h
  simp only [map_mul,project_enter] at eq
  have inside (a : N) : a.val ∈ H := (large _).mpr ((small.upper _).mp a.prop).2
  have hv : project L ι k v.val ∈ H := by
    apply (Subgroup.mem_normalizer_iff.mp (large.norm d) _).mpr
    have he : x * project L ι k v.val * x⁻¹ = b.val⁻¹ * a.val := by
      apply mul_left_cancel (a:=b.val)
      rw [← mul_assoc,← mul_assoc,← eq,mul_inv_cancel_right,mul_inv_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (inside b)) (inside a)
  exact ⟨⟨_,(small.upper _).mpr ⟨integral_kernel v,(large _).mp hv⟩⟩,eq⟩


end BUFM.Control.Panel

end
end


-- Positive.KernelPrefixes
section





/-! # Coincidence of the upper and the Iwahori representatives -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

def Place.residueDigits (A : Place.{u}) : Digits A.O A.π A.K := by
  refine of_residue (⟨A.π,A.integral⟩ : A.O) A.nonzero A.red A.onto ?_
  intro x
  rw [A.kernel]
  exact ⟨fun ⟨a,h⟩ ↦ ⟨a,Subtype.ext h⟩,fun ⟨a,h⟩ ↦ ⟨a,congrArg Subtype.val h⟩⟩

variable [Fintype J] [Fact p.Prime]

theorem Levels.repsAt (S : Levels P L ι) (small : TriangularLevel (L k).O N N)
    (large : FullUpper H) (h : Shape e (L k).π s) (hl : 0 < l) (hu : l ≤ n)
    (R : OrdinaryReps N (s l) I) :
    ∃ B : OrdinaryReps (kernelGroup S.χ)
        (monomials L (Pi.mulSingle k (initialShift e l))) I,
      ∀ i, B.line i = enter L ι k (R.line i) := by
  let X := Pi.mulSingle (f:=fun _ : J ↦ Element ι) k (initialShift e l)
  obtain ⟨B,b,hB,⟨T⟩⟩ := S.atlas.count X
  obtain ⟨C,_,_⟩ := T.adjust _ (S.atlas.normal X) (S.atlas.fix X)
  have he : enter L ι k (s l) = monomials L X := by
    rw [shape_entry h hl hu]
    exact enter_monomial _
  refine promote R C.below he ?_ (enter_upper S small) ?_
  · have hc := (h.contracts_index (L k).residueDigits small
      (L k).integral (L k).nonzero hl hu R).2
    rw [hc,S.card,hB,prefix_degree _ _ _ hu]
  · intro a b v hv
    rw [← he] at hv
    exact upper_intersection S small large (h l hl hu).choose a b v hv

end BUFM.Control.Panel

end
end


-- Positive.LocalRegular
section



/-! # Invertibility on a finite-dimensional space of retained invariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

variable [Fintype J] [Fact p.Prime] {F W B : Type u}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    {r : localGL L ι k →* Module.End F W} {b : B →ₗ[F] W}

namespace Levels

abbrev FixedAt (S : Levels P L ι) (k : J)
    (r : localGL L ι k →* Module.End F W) (v : W) :=
  FixedKernel S.χ (r.comp (project L ι k)) v

omit [Fintype J] [Fact p.Prime] [CharZero F] in
theorem fixed_upper {v : W} (h : S.FixedAt k r v)
    (small : TriangularLevel (L k).O N N) (a : N) : r a.val v = v := by
  obtain ⟨u,hu,he⟩ := enter_upper S small a
  have t := h u hu
  change r (project L ι k (S.U.subtype u)) v = v at t
  rwa [he,project_enter] at t

def over (S : Levels P L ι) (F : Type u) [Field F] :
    Levels (⟨P.q,P.pos,P.deep,fun _ ↦ 1⟩ : Parameters J F p j) L ι :=
  ⟨S.card,S.δ,S.onto,S.U,S.membership,S.χ,S.read⟩

theorem positive_unit [FiniteDimensional F B] (S : Levels P L ι) (hj : 0 < j)
    (small : TriangularLevel (L k).O N N) (large : FullUpper H)
    (h : Shape e (L k).π s) (hl : 0 < l) (hu : l ≤ n)
    (hi : Function.Injective b) (hf : ∀ x, S.FixedAt k r (b x))
    (R : OrdinaryReps N (s l) I) (a : Module.End F B)
    (ha : ∀ x, positiveSum r R (b x) = b (a x)) : IsUnit a := by
  obtain ⟨C,hC⟩ := S.repsAt small large h hl hu R
  apply (S.over F).atlas.unit hj C hi hf a
  intro x
  rw [← ha]
  simp only [positiveSum,LinearMap.sum_apply,hC,MonoidHom.comp_apply,project_enter]
end Levels

end BUFM.Control.Panel

end
end


-- Positive.KernelProjection
section




/-! # Injectivity of the upper Jacquet projection on retained invariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

variable [Fintype J] [Fact p.Prime] {F W B : Type u}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    {r : localGL L ι k →* Module.End F W} {b : B →ₗ[F] W}

/-- A stable space for the elementary translations, with the actual
representatives in the integral upper unipotent subgroup. -/
def StablePrefixes (n : ℕ) (N : Subgroup (localGL L ι k))
    (s : ℕ → localGL L ι k) (r : localGL L ι k →* Module.End F W) (b : B →ₗ[F] W) :=
  ∀ l : ℕ, 0 < l → l ≤ n →
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps N (s l) I)
      (a : Module.End F B), ∀ x, positiveSum r R (b x) = b (a x)

theorem Levels.jacquet [FiniteDimensional F B] (S : Levels P L ι) (hj : 0 < j)
    (small : TriangularLevel (L k).O N N) (large : FullUpper H)
    (clear : ∀ x : (L k).F, ∃ m : ℕ, (L k).π^m * x ∈ (L k).O)
    (h : Shape e (L k).π s) (smooth : Smooth (r.comp N.subtype))
    (hi : Function.Injective b) (hf : ∀ x, S.FixedAt k r (b x))
    (ha : StablePrefixes n N s r b) :
    Function.Injective ((Torus.image r H).comp b) := by
  have hu : RegularOn N r b (regularElement s n) := by
    apply RegularOn.of_prefixes
    intro l hl hu
    obtain ⟨I,i,R,a,he⟩ := ha _ hl hu
    exact ⟨(h.contracts_index (L k).residueDigits small (L k).integral (L k).nonzero
      hl hu R).1,I,i,R,a,S.positive_unit hj small large h hl hu hi hf R a he,he⟩
  obtain ⟨hs,I,i,R,a,h₀,h₁⟩ := hu
  have full := h.exhausts small (fun x hx ↦ (large x).mp hx)
    (L k).integral (L k).nonzero clear
  have fix := fun g : N ↦ fun x ↦ Levels.fixed_upper (hf x) small g
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  apply survives_space hs full smooth hi fix h₁ h₀ hn
  exact (Submodule.Quotient.mk_eq_zero _).mp hx


end BUFM.Control.Panel

end
end


-- Positive.ReductionAction
section


/-! # The stabilizer of the standard residue flag is the Iwahori -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

variable {A B : (Matrix ι ι P.F)ˣ}

open Positions
variable {D : Matrix ι ι P.O}

def linear (P : Place.{u}) : P.hyp ι →* Module.End P.K (ι → P.K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp P.reduction)

theorem linear_lift (P : Place.{u}) (u : (ι → P.K) ≃ₗ[P.K] (ι → P.K)) :
    ∃ g : P.hyp ι, P.linear g = u.toLinearMap := by
  let v := (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm u
  let w := (Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv).symm v
  obtain ⟨g,hg⟩ := P.reduce_onto w
  refine ⟨g,?_⟩
  change Matrix.toLinAlgEquiv' (P.reduction g).val = _
  rw [hg]
  exact congrArg Units.val ((Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv).apply_symm_apply v)

theorem linear_at (g : P.hyp ι) (i j : ι) :
    P.linear g (Pi.basisFun P.K ι j) i = (P.reduction g).val i j := by
  change Matrix.toLinAlgEquiv' (P.reduction g).val _ _ = _
  rw [toLinAlgEquiv'_apply,Pi.basisFun_apply,mulVec_single_one]
  rfl

theorem stabilizer (g : P.hyp ι) :
    (∀ i, (flag (Pi.basisFun P.K ι) i).map (P.linear g) = flag (Pi.basisFun P.K ι) i)
    ↔ P.ordinary g.val := by
  let b := Pi.basisFun P.K ι
  rw [reduction_criterion]
  constructor
  · intro h i j hj
    have u : P.linear g (b j) ∈ (flag b j).map (P.linear g) :=
      ⟨_,(self_step b j).1,rfl⟩
    rw [show (flag b j).map (P.linear g) = _ from h j] at u
    by_contra t
    apply not_le_of_gt (show j < i from hj)
    refine at_most.mp u i ?_
    rw [Pi.basisFun_repr,linear_at]
    exact t
  intro h i
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,at_most]
    intro l t
    rw [Pi.basisFun_repr,linear_at] at t
    exact le_trans (le_of_not_gt fun s ↦ t (h s)) hj
  · have hi : Function.Injective (P.linear g) := (linearAction P.linear g).injective
    exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.le

end Place
end BUFM.Control.Panel

end
end


-- Positive.IntegralPermutation
section


/-! # The integral permutation matrices and their action after reduction -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

variable {A B : (Matrix ι ι P.F)ˣ}

open Positions
variable {D : Matrix ι ι P.O}

theorem lattice_preserved (h : ∀ i j, A.val i j ∈ P.O)
    (h' : ∀ i j, A.inv i j ∈ P.O) : A ∈ P.hyp ι := by
  let B : Matrix ι ι P.O := Matrix.of fun i j ↦ ⟨A.val i j,h i j⟩
  let C : Matrix ι ι P.O := Matrix.of fun i j ↦ ⟨A.inv i j,h' i j⟩
  have hi : Function.Injective (P.O.subtype.mapMatrix (m:=ι)) :=
    Matrix.map_injective (f:=P.O.subtype) Subtype.val_injective
  have hB : P.O.subtype.mapMatrix B = A.val := rfl
  have hC : P.O.subtype.mapMatrix C = A.inv := rfl
  have u : B*C = 1 := hi (by rw [map_mul,hB,hC,Units.val_inv,map_one])
  have v : C*B = 1 := hi (by rw [map_mul,hB,hC,Units.inv_val,map_one])
  exact ⟨⟨B,C,u,v⟩,Units.ext hB⟩

theorem constant_val (P : Place.{u}) (σ : Equiv.Perm ι) (i j : ι) :
    (P.mono (constant σ)).val i j = if σ j = i then 1 else 0 := by
  change P.mat (constant σ) _ _ = _
  simp [mat,constant]

theorem constant_integral (P : Place.{u}) (σ : Equiv.Perm ι) :
    P.mono (constant σ) ∈ P.hyp ι := by
  have u (σ : Equiv.Perm ι) (i j : ι) : (P.mono (constant σ)).val i j ∈ P.O := by
    rw [constant_val]
    split
    · exact P.O.one_mem
    · exact P.O.zero_mem
  apply lattice_preserved (u _)
  intro i j
  change (P.mono (constant σ))⁻¹.val i j ∈ P.O
  rw [← map_inv,← map_inv]
  exact u _ _ _

theorem permutes (P : Place.{u}) (σ : Equiv.Perm ι) (i : ι) :
    P.linear ⟨_,P.constant_integral σ⟩ (Pi.basisFun P.K ι i) =
      Pi.basisFun P.K ι (σ i) := by
  funext t
  rw [linear_at,Pi.basisFun_apply]
  by_cases h : σ i = t
  · subst t
    rw [reduction_entry _ _ _ 1 (by simp [constant_val]),map_one,Pi.single_eq_same]
  rw [reduction_entry _ _ _ 0 (by simp [constant_val,h]),map_zero,
    Pi.single_eq_of_ne (Ne.symm h)]

end Place
end BUFM.Control.Panel

end
end


-- Positive.ProductResidueAction
section


/-! # All the residue actions at the hyperspecial places -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

def hyperspecial (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Subgroup (ProductGroup L ι) := Subgroup.pi Set.univ fun k ↦ (L k).hyp ι

def component (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] (k : J) :
    hyperspecial L ι →* (L k).hyp ι where
  toFun g := ⟨g.val k,g.prop k (Set.mem_univ _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def residue (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] (k : J) :
    hyperspecial L ι →* Module.End (L k).K (ι → (L k).K) :=
  (L k).linear.comp (component L ι k)

abbrev Flags (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :=
  Variety (K:=fun k ↦ (L k).K) (residue L ι)

def base (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] : Flags L ι :=
  standard _

theorem lifts (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Lifts (K:=fun k ↦ (L k).K) (residue L ι) := by
  intro u
  choose g hg using fun k ↦ (L k).linear_lift (u k)
  exact ⟨⟨fun k ↦ (g k).val,fun k _ ↦ (g k).prop⟩,hg⟩

theorem trans (z : Flags L ι) : ∃ h : hyperspecial L ι, h • base L ι = z :=
  Variety.transitive (lifts _ _) _

def permutation (L : J → Place.{u}) (σ : WeylGroup J ι) : hyperspecial L ι :=
  ⟨monomials L (embed σ),fun k _ ↦ (L k).constant_integral (σ k)⟩

theorem perm (L : J → Place.{u}) (σ : WeylGroup J ι) :
    Permutes (K:=fun k ↦ (L k).K) (residue L ι) (permutation L σ) σ :=
  fun k i ↦ (L k).permutes (σ k) i

theorem preserves (g : hyperspecial L ι) :
    g • base L ι = base L ι ↔ ∀ k, (L k).ordinary (g.val k) := by
  constructor
  · intro h k
    exact (Place.stabilizer (component L ι k g)).mp
      (fun i ↦ congrArg (fun z : Flags L ι ↦ z.chain k i) h)
  intro h
  apply Variety.ext
  funext k i
  exact (Place.stabilizer (component L ι k g)).mpr (h k) i

end BUFM.Control.Panel

end
end


-- Positive.IntegralIwahori
section


/-! # The Iwahori subgroup and the reduced diagonal entries -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

def iw (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Subgroup (ProductGroup L ι) :=
  (MulAction.stabilizer (hyperspecial L ι) (base L ι)).map (hyperspecial L ι).subtype

theorem iw_le (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    iw L ι ≤ hyperspecial L ι := Subgroup.map_subtype_le _

theorem iw_entry (A : ProductGroup L ι) :
    A ∈ iw L ι ↔ ∀ k, (L k).ordinary (A k) := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact (preserves a).mp (MulAction.mem_stabilizer_iff.mp h)
  intro h
  let g : hyperspecial L ι := ⟨A,fun k _ ↦ Place.include_ordinary (h k)⟩
  exact ⟨g,MulAction.mem_stabilizer_iff.mpr ((preserves g).mpr h),rfl⟩

theorem iw_cell (L : J → Place.{u}) (σ : WeylGroup J ι) :
    Cell (iw L ι) (hyperspecial L ι) (base L ι) (permutation L σ)
      (fun z ↦ relative (base L ι) z = σ) :=
  Variety.cell (lifts _ _) (perm _ _) (iw_le _ _)
    fun g ↦ (preserves g).trans (iw_entry _).symm

def residueMat (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] (k : J) :
    iw L ι →* (Matrix ι ι (L k).K)ˣ :=
  (L k).reduction.comp ((component L ι k).comp (Subgroup.inclusion (iw_le _ _)))

theorem triangular (A : iw L ι) (k : J) :
    (residueMat L ι k A).val.BlockTriangular id :=
  (Place.reduction_criterion _).mp ((iw_entry _).mp A.prop k)

theorem diagonal_ne (A : iw L ι) (k : J) (i : ι) :
    (residueMat L ι k A).val i i ≠ 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (residueMat L ι k A).isUnit
  rw [Matrix.det_of_upperTriangular (triangular _ _),isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ _)

def diagonalUnit (L : J → Place.{u}) (k : J) (i : ι) : iw L ι →* (L k).Kˣ where
  toFun A := Units.mk0 _ (diagonal_ne A k i)
  map_one' := by
    apply Units.ext
    change (residueMat L ι k 1).val i i = 1
    rw [map_one,Units.val_one,Matrix.one_apply_eq]
  map_mul' A B := by
    apply Units.ext
    change (residueMat L ι k (A*B)).val i i =
      (residueMat L ι k A).val i i * (residueMat L ι k B).val i i
    rw [map_mul,Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
    · intro j _ h
      rcases lt_or_gt_of_ne h with t|t
      · rw [triangular A k t,zero_mul]
      · rw [triangular B k t,mul_zero]
    · simp

end BUFM.Control.Panel

end
end


-- Positive.IntegralQuotient
section


/-! # The product diagonal quotient from the residual characters -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

def retained (δ : ∀ k, (L k).Kˣ →* Component p j) (ι : Type u)
    [LinearOrder ι] [Fintype ι] : iw L ι →* GroupOf (J × ι) (p^(2*j)) where
  toFun g t := δ t.1 (diagonalUnit L t.1 t.2 g)
  map_one' := by funext t; simp
  map_mul' g h := by funext t; simp

theorem diagonal_read (g : iw L ι) (k : J) (i : ι) (r : (L k).Oˣ)
    (h : (g.val k).val i i = r.val.val) :
    diagonalUnit L k i g = (L k).residueUnits r := by
  apply Units.ext
  exact Place.reduction_entry (component L ι k (Subgroup.inclusion (iw_le _ _) g)) i i r.val h

structure Characters (P : Parameters J O p j) (L : J → Place.{u}) where
  card : ∀ k, Fintype.card (L k).K = P.q k
  δ : ∀ k, (L k).Kˣ →* Component p j
  onto : ∀ k, Function.Surjective (δ k)

def Characters.levels (D : Characters P L) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Levels P L ι where
  card := D.card
  δ := D.δ
  onto := D.onto
  U := iw L ι
  membership := iw_entry
  χ := retained D.δ ι
  read g k i r h := congrArg (D.δ k) (diagonal_read g k i r h)

theorem Characters.surjective (D : Characters P L) (ι : Type u)
    [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J] [Fact p.Prime] :
    Function.Surjective (retained D.δ ι) := (D.levels ι).atlas.onto

end BUFM.Control.Panel

end
end


-- Positive.PanelStabilizers
section





/-! # One faithful arithmetic projection controls both flag and diagonal stabilizers -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

inductive ArithmeticAt (p j : ℕ) [Fact p.Prime] (L : J → Place.{u}) (ι M : Type u)
    [LinearOrder ι] [Fintype ι] [MulAction (ProductGroup L ι) M] : Prop
  | atPrime {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharP (ResidueField R) p] {b : ℕ}
    (boundDepth : 2 + Fintype.card ι ≤ b)
    (size : ∀ k, p^(2*j+bound p R ι) ∣ Nat.card (L k).K - 1)
    (projection : ∀ z : M, Finite (stabilizer (hyperspecial L ι) z) ∧
      ∃ s : stabilizer (hyperspecial L ι) z →* Matrix ι ι R,
        Function.Injective s ∧ ∀ g, (reduce p b s g).BlockTriangular id)

theorem ArithmeticAt.atDepth (h : ArithmeticAt p j L ι M)
    (Q : FlagQuotient Δ (hyperspecial L ι) M W X (Flags L ι)) : Q.AtDepth p := by
  cases h with
  | @atPrime R _ _ _ _ _ _ b hb hq hp =>
    refine .matrices (R:=R) (ι:=ι) (K:=fun k ↦ (L k).K) ?_ hb
      (fun k ↦ (pow_dvd_pow p (Nat.le_add_left _ _)).trans (hq k))
    intro x
    obtain ⟨ht,s,hi,hu⟩ := hp (Q.lift x)
    exact ⟨ht,s,fun k ↦ (residue L ι k).comp (stabilizer _ (Q.lift x)).subtype,hi,hu,
      ⟨Variety.restrict _⟩⟩

omit [Fact p.Prime] in
def subStabilizer (z : M) :
    stabilizer (iw L ι) z →* stabilizer (hyperspecial L ι) z where
  toFun g := ⟨Subgroup.inclusion (iw_le _ _) g.val,g.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fact p.Prime] in
theorem subStabilizer_inj (z : M) : Function.Injective (subStabilizer (L:=L) (ι:=ι) z) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun g ↦ g.val.val) h))

end BUFM.Control.Panel

end
end


-- Positive.PanelFreeness
section


/-! # Triviality of the retained diagonal characters on the arithmetic stabilizers -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

theorem component_kill {F : Type u} [Field F] [Finite F] (φ : Fˣ →* Component p j)
    {b : ℕ} (hq : p^(2*j+b) ∣ Nat.card F - 1) {x : Fˣ} (hx : x^(p^b) = 1) :
    φ x = 1 := by
  let ψ : Fˣ →* ULift.{u} (Component p j) := MulEquiv.ulift.symm.toMonoidHom.comp φ
  have t (y : Fˣ) : ψ y ^ (p^(2*j)) = 1 := by
    apply MulEquiv.ulift.injective
    rw [map_pow,map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  exact congrArg ULift.down (away_kill ψ t hq hx)

theorem ArithmeticAt.kills (h : ArithmeticAt p j L ι M)
    (δ : ∀ k, (L k).Kˣ →* Component p j)
    (z : M) (g : iw L ι) (hg : g • z = z) :
    retained δ ι g = 1 := by
  cases h with
  | @atPrime R _ _ _ _ _ _ b hb hq hp =>
    obtain ⟨hT,s,hi,_⟩ := hp z
    let H := stabilizer (iw L ι) z
    let c : H →* GroupOf (J × ι) (p^(2*j)) := (retained δ ι).comp H.subtype
    haveI : Finite H := Finite.of_injective _ (subStabilizer_inj z)
    have hd : IsPGroup p (GroupOf (J × ι) (p^(2*j))) :=
      fun d ↦ ⟨2*j,Coefficients.pow_group d⟩
    refine stable_kill c hd ?_ ⟨g,mem_stabilizer_iff.mpr hg⟩
    intro v hv
    have h₀ : Function.Injective ((s.comp (subStabilizer z)) : H → Matrix ι ι R) :=
      hi.comp (subStabilizer_inj z)
    have e := power_bound (p:=p) (r:=s.comp (subStabilizer z)) h₀ hv
    funext t
    obtain ⟨k,i⟩ := t
    let d := (diagonalUnit L k i).comp H.subtype
    exact component_kill (δ k) (hq k) (x:=d v) (by rw [← map_pow,e,map_one])

end BUFM.Control.Panel

end
end


-- Positive.StandardBorel
section



/-! # The upper Borel, its diagonal projection and the hyperspecial subgroup -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1300000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open Jacquet Jacquet.Series

def standardB (P : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    Subgroup (Matrix ι ι P.F)ˣ where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun {g h} hg hh ↦ Matrix.BlockTriangular.mul hg hh
  inv_mem' := by
    intro g hg
    letI := g.invertible
    change g.inv.BlockTriangular id
    rw [← Matrix.inv_eq_left_inv g.inv_val]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem upper_entry (g : P.standardB ι) (h : j < i) : g.val.val i j = 0 :=
  g.prop h

theorem upper_prod (g h : P.standardB ι) (i : ι) :
    (g*h).val.val i i = g.val.val i i * h.val.val i i := by
  rw [Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h₀|h₀
    · rw [upper_entry g h₀,zero_mul]
    rw [upper_entry h h₀,mul_zero]
  · simp

def upperValue (g : P.standardB ι) (i : ι) : P.Fˣ :=
  Units.mkOfMulEqOne (g.val.val i i) (g⁻¹.val.val i i) (by
    rw [← upper_prod,mul_inv_cancel]
    exact Matrix.one_apply_eq _)

def diagonalMap (P : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    P.standardB ι →* (ι → P.Fˣ) where
  toFun := upperValue
  map_one' := by ext i; exact Matrix.one_apply_eq _
  map_mul' g h := by ext i; exact upper_prod g h i

theorem read_upper (g : P.standardB ι) (i : ι) :
    (P.diagonalMap ι g i).val = g.val.val i i := rfl

def fullTorus (P : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    (ι → P.Fˣ) →* (Matrix ι ι P.F)ˣ where
  toFun t := Units.mk (diagonal fun i ↦ (t i).val) (diagonal fun i ↦ (t i).inv)
    (by rw [diagonal_mul_diagonal];simp [Units.val_inv,diagonal_one])
    (by rw [diagonal_mul_diagonal];simp [Units.inv_val,diagonal_one])
  map_one' := Units.ext (diagonal_one (n := ι) (α := P.F))
  map_mul' t s := Units.ext (diagonal_mul_diagonal _ _).symm

theorem torus_matrix (t : ι → P.Fˣ) :
    (P.fullTorus ι t).val = diagonal (fun i ↦ (t i).val) := rfl

theorem torus_upper (t : ι → P.Fˣ) : P.fullTorus ι t ∈ P.standardB ι :=
  blockTriangular_diagonal _

theorem torus_project (t : ι → P.Fˣ) :
    P.diagonalMap ι ⟨P.fullTorus ι t,torus_upper t⟩ = t := by
  ext i
  exact diagonal_apply_eq (fun j ↦ (t j).val) i

end Place
end BUFM.Control.Panel

end
end


-- Positive.BorelValuations
section



/-! # Orders of diagonal entries on the upper Borel -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1300000

namespace Place
variable {P : Place.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x y : Element ι} {i j a b : ι}

open Jacquet Jacquet.Series

def uniformizer (P : Place.{u}) : P.Fˣ := Units.mk0 P.π P.nonzero

def unitEmbed (P : Place.{u}) : P.Oˣ →* P.Fˣ :=
  Units.map P.O.subtype.toMonoidHom

structure Valuation (P : Place.{u}) extends Torus.Discrete P.Fˣ P.uniformizer where
  integral_iff : ∀ x : P.Fˣ, x.val ∈ P.O ↔ 0 ≤ order x

theorem hyp_entry {g : (Matrix ι ι P.F)ˣ} (hg : g ∈ P.hyp ι) (i j : ι) :
    g.val i j ∈ P.O := by
  obtain ⟨a,rfl⟩ := hg
  exact (a.val i j).property

namespace Valuation
variable (d : Valuation P)

theorem inverse (u : P.Fˣ) : d.order u⁻¹ = -d.order u := by
  have h := d.mul u⁻¹ u
  rw [inv_mul_cancel,d.toDiscrete.one] at h
  omega

theorem zero_if {u : P.Fˣ} (h : u.val ∈ P.O) (h' : u⁻¹.val ∈ P.O) : d.order u = 0 := by
  have h₀ := (d.integral_iff _).mp h
  have h₁ := (d.integral_iff _).mp h'
  rw [d.inverse] at h₁
  omega

theorem zero_units (u : P.Oˣ) : d.order (P.unitEmbed u) = 0 := by
  apply d.zero_if
  · exact u.val.property
  rw [← map_inv]
  exact u⁻¹.val.property

def orders (hi : FactorsThrough (P.standardB ι) (P.hyp ι)) :
    Orders (P.standardB ι) (P.hyp ι) ι where
  split := hi
  ord b i := d.order (P.diagonalMap ι b i)
  add b c i := by rw [map_mul,Pi.mul_apply,d.mul]
  trivial b h i := by
    apply d.zero_if
    · exact hyp_entry h i i
    rw [← Pi.inv_apply,← map_inv]
    exact hyp_entry ((P.hyp ι).inv_mem h) i i

end Valuation

end Place
end BUFM.Control.Panel

end
end


-- Positive.SmoothTorusTwists
section


/-! # Unramified variation of smooth torus characters -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Jacquet
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}


namespace Place.Valuation
variable (d : P.Valuation) {u : F} (hu : u ≠ 0)
    (η : P.Fˣ →* F)

def unramified : P.Fˣ →* F where
  toFun t := u ^ d.order t
  map_one' := by rw [d.toDiscrete.one,zpow_zero]
  map_mul' t s := by rw [d.mul,zpow_add₀ hu]

theorem unramified_unit (x : P.Oˣ) : d.unramified hu (P.unitEmbed x) = 1 := by
  change u ^ d.order _ = _
  rw [d.zero_units,zpow_zero]

theorem unramified_value : d.unramified hu P.uniformizer = u := by
  change u ^ d.order _ = _
  rw [d.uniformizer,zpow_one]

def finitePart : P.Fˣ →* F :=
  η * d.unramified (inv_ne_zero ((Group.isUnit P.uniformizer).map η).ne_zero)

def vary : P.Fˣ →* F := d.finitePart η * d.unramified hu

theorem vary_unit (x : P.Oˣ) : d.vary hu η (P.unitEmbed x) = η (P.unitEmbed x) := by
  simp only [vary,finitePart,MonoidHom.mul_apply,d.unramified_unit,mul_one]

theorem vary_value : d.vary hu η P.uniformizer = u := by
  simp only [vary,finitePart,MonoidHom.mul_apply,d.unramified_value,
    mul_inv_cancel₀ ((Group.isUnit P.uniformizer).map η).ne_zero,one_mul]

theorem same (h : η P.uniformizer = u) : d.vary hu η = η := by
  ext t
  change (η t * ((η P.uniformizer)⁻¹ ^ d.order t)) * u^d.order t = η t
  rw [h,inv_zpow,mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hu),mul_one]

variable [TopologicalSpace P.Fˣ] [IsTopologicalGroup P.Fˣ]

theorem vary_open (hd : IsOpen {t | d.order t = 0})
    (hη : IsOpen (η.ker : Set P.Fˣ)) :
    IsOpen ((d.vary hu η).ker : Set P.Fˣ) := by
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : P.Fˣ))
  refine Filter.mem_of_superset ((hd.inter hη).mem_nhds ⟨d.toDiscrete.one,η.ker.one_mem⟩) ?_
  rintro t ⟨ht,h₀⟩
  change d.order t = 0 at ht
  change η t = 1 at h₀
  change η t * (η P.uniformizer)⁻¹ ^ d.order t * u ^ d.order t = 1
  rw [h₀,ht,zpow_zero,zpow_zero,one_mul,one_mul]
end Place.Valuation

end BUFM.Control.Panel

end
end


-- Positive.ZeroValuationUnits
section




/-! # The valuation-zero subgroup and a single coordinate of the integral torus -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000


open Rectangle
namespace Place
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Place.{u}} {n : ℕ}

theorem Valuation.preimage (d : P.Valuation) {x : P.Fˣ} (hx : d.order x = 0) :
    ∃ y : P.Oˣ, P.unitEmbed y = x := by
  have hi : 0 ≤ d.order x⁻¹ := by rw [d.inverse,hx,neg_zero]
  let a : P.O := ⟨x.val,(d.integral_iff _).mpr hx.ge⟩
  let b : P.O := ⟨x⁻¹.val,(d.integral_iff _).mpr hi⟩
  let y : P.Oˣ := ⟨a,b,Subtype.ext x.val_inv,Subtype.ext x.inv_val⟩
  exact ⟨y,Units.ext rfl⟩

theorem torus_one (P : Place.{u}) : P.torus (fun _ : ι ↦ 1) = 1 :=
  Units.ext (diagonal_one (n:=ι) (α:=P.F))

theorem torus_single (e : ι ≃o Fin n) (i : Fin n) (a : P.Oˣ) :
    P.torus (fun z ↦ if e z = i then a else 1) = axis e i (P.unitEmbed a) := by
  apply Units.ext
  apply congrArg Matrix.diagonal
  funext z
  dsimp only [entryAt]
  split <;> rfl

end Place

end BUFM.Control.Panel

end
end
