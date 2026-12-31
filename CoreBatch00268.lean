import CoreBatch00259
import CoreBatch00257
import CoreBatch00255
import CoreBatch00260
import CoreBatch00112
import CoreBatch00203
import CoreBatch00250
import CoreBatch00258


-- Positive.UnitEvaluation
section



/-! # The inertia generator on the diagonal kernel -/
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

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

def Calibrated (S : Levels P L ι) (D : Frame (L k) ι n) : Prop :=
  S.δ k ((L k).residueUnits D.unit) = Multiplicative.ofAdd 1

omit [Fintype J] [DecidableEq J] in
theorem of_reciprocity {Z : MarkedSet p J} (A : ResidueMaps Z P L)
    (h : (L k).residueUnits D.unit = A.unit k) : Calibrated (A.chars.levels ι) D := by
  rw [Calibrated,h]
  exact A.calibrated k

omit [Fintype J] [Fact p.Prime] in
theorem Calibrated.read (hc : Calibrated S D) (a : ι) :
    S.χ ⟨_,S.diagonal_mem D a⟩ = generator (p^(2*j)) (k,a) := by
  funext ⟨i,z⟩
  by_cases hi : i = k
  · subst i
    let r := if z = a then D.unit else 1
    have hd : ((enter L ι k (D.δ a)) k).val z z = r.val.val := by
      rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same,Frame.δ,Place.torus_at]
    rw [S.read _ _ _ r hd]
    by_cases hz : z = a
    · subst z
      simp only [r,if_true,generator]
      exact hc
    simp [r,hz,generator]
  have hd : ((enter L ι k (D.δ a)) i).val z z = 1 := by
    rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_of_ne hi,Units.val_one,Matrix.one_apply_eq]
  rw [S.read _ _ _ 1 hd,map_one,map_one]
  simp [generator,hi]

omit [Fintype J] [Fact p.Prime] in
theorem Calibrated.act [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (hc : Calibrated S D) (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    (a : ι) (x : Y → O) (m : M) :
    shift (generator (p^(2*j)) (k,a)) x (Q.π m) =
      x (Q.π ((enter L ι k (D.δ a))⁻¹ • m)) := by
  rw [← hc.read a]
  exact congrArg x (ha ⟨_,S.diagonal_mem D a⟩ m).symm

end BUFM.Control.Panel

end
end


-- Positive.LocalProjection
section



/-! # The equivariant projection of automorphic functions to a local constituent -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

def atTranslate (Q : Level M Y) (g : localGL L ι k) (x : Y → O) (m : M) : F :=
  algebraMap O F (x (Q.π ((enter L ι k g)⁻¹ • m)))

/-- The restriction of a projection to the space of automorphic functions
containing the local translates of this level. -/
structure LocalProjection (Q : Level M Y) (V : (Y → O) →ₗ[O] (Z → F))
    (r : localGL L ι k →* Module.End F W) (b : (Z → F) →ₗ[F] W) where
  space : Submodule F (M → F)
  proj : space →ₗ[F] W
  contains : ∀ (g : localGL L ι k) (x : Y → O), atTranslate Q g x ∈ space
  projects : ∀ g x, proj ⟨atTranslate Q g x,contains g x⟩ = r g (b (V x))

namespace LocalProjection
variable (A : LocalProjection Q V r b)

def image (g : localGL L ι k) (x : Y → O) : A.space :=
  ⟨_,A.contains g x⟩

include A

omit [Fintype J] [Fact p.Prime] in
theorem pull (x : Y → O) (m : M) :
    (A.image 1 x).val m = algebraMap O F (x (Q.π m)) := by
  simp [image,atTranslate]

omit [Fintype J] [Fact p.Prime] in
theorem original (x : Y → O) : A.proj (A.image 1 x) = b (V x) := by
  rw [image,A.projects,map_one,Module.End.one_apply]

omit [Fintype J] [Fact p.Prime] in
theorem with_sum (g : I → localGL L ι k) (x y : Y → O)
    (he : ∀ m, y (Q.π m) = ∑ i, x (Q.π ((enter L ι k (g i))⁻¹ • m))) :
    b (V y) = (∑ i, r (g i)) (b (V x)) := by
  have ht : A.image 1 y = ∑ i, A.image (g i) x := by
    apply Subtype.ext
    funext m
    rw [A.pull,he,map_sum,Submodule.coe_sum,Finset.sum_apply]
    rfl
  rw [← A.original,ht,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ A.projects _ _

omit [Fintype J] [Fact p.Prime] in
theorem single (g : localGL L ι k) (x y : Y → O)
    (he : ∀ m, y (Q.π m) = x (Q.π ((enter L ι k g)⁻¹ • m))) :
    b (V y) = r g (b (V x)) := by
  have ht : A.image 1 y = A.image g x := by
    apply Subtype.ext
    funext m
    rw [A.pull,he]
    rfl
  rw [← A.original,ht]
  exact A.projects _ _
end LocalProjection

end BUFM.Control.Panel

end
end


-- Positive.ProjectedTranslations
section



/-! # The unnormalized coweights on a projected space of functions -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

namespace LocalProjection
variable (A : LocalProjection Q V r b) (h : PrefixMatrices D r b T U)
include A h ha

omit [Fintype J] [Fact p.Prime] in
theorem diagonal (hc : Calibrated S D) (a : ι) (x : Y → O) :
    V (shift (generator (p^(2*j)) (k,a)) x) = U a *ᵥ V x := by
  apply h.injective
  rw [← h.units]
  exact A.single _ _ _ (hc.act ha a x)

include hk in
theorem positive (a : ι) (t : Bool) (x : Y → O) :
    V (S.atlas.op hk (Alcove.chain (k,a) t) x) = T (width D.e a t) *ᵥ V x := by
  rcases (width D.e a t).eq_zero_or_pos with he|he
  · rw [empty_prefix hk ha a t he,he,h.empty,one_mulVec,Module.End.one_apply]
  obtain ⟨I,f,R,hr⟩ := h.sums _ he (width_le D.e a t)
  apply h.injective
  rw [← hr]
  exact A.with_sum R.line _ _ (via_prefix hk a t he R x)
end LocalProjection

end BUFM.Control.Panel

end
end


-- Positive.ProductProjection
section



/-! # A single equivariant projection at all auxiliary places -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

open Levels
variable {R : ProductGroup L ι →* Module.End F W}
    (hb : FixedChart (R.comp (kernelGroup S.χ).subtype) b)

def productTranslate (Q : Level M Y) (g : ProductGroup L ι) (x : Y → O) (m : M) : F :=
  algebraMap O F (x (Q.π (g⁻¹ • m)))

structure ProductProjection (Q : Level M Y) (V : (Y → O) →ₗ[O] (Z → F))
    (R : ProductGroup L ι →* Module.End F W) (b : (Z → F) →ₗ[F] W) where
  space : Submodule F (M → F)
  proj : space →ₗ[F] W
  contains : ∀ (g : ProductGroup L ι) (x : Y → O), productTranslate Q g x ∈ space
  projects : ∀ g x, proj ⟨productTranslate Q g x,contains g x⟩ = R g (b (V x))

namespace ProductProjection
variable (A : ProductProjection Q V R b)

def extension := Classical.choose (LinearMap.exists_extend A.proj)

omit [Fintype J] [Fact p.Prime] [DecidableEq J] in
theorem translates (g : ProductGroup L ι) (x : Y → O) :
    A.extension (productTranslate Q g x) = R g (b (V x)) := by
  have hh : A.extension.comp A.space.subtype = A.proj :=
    Classical.choose_spec (LinearMap.exists_extend A.proj)
  exact (LinearMap.congr_fun hh ⟨_,A.contains g x⟩).trans (A.projects g x)

omit [Fintype J] [Fact p.Prime] [DecidableEq J] in
theorem original (x : Y → O) :
    A.extension (fun m ↦ algebraMap O F (x (Q.π m))) = b (V x) := by
  have h : productTranslate Q (1 : ProductGroup L ι) x =
      fun m ↦ algebraMap O F (x (Q.π m)) := by funext m; simp [productTranslate]
  rw [← h,A.translates,map_one,Module.End.one_apply]

def restrictAt (k : J) (hb : FixedChart (R.comp (kernelGroup S.χ).subtype) b) :
    LocalProjection Q V (S.inside k R) (insideBasis k hb) where
  space := (S.awaySpace k R).comap A.extension
  proj := (A.extension.comp ((S.awaySpace k R).comap A.extension).subtype).codRestrict _
    (fun y ↦ y.property)
  contains g x := by
    change A.extension (productTranslate Q (enter L ι k g) x) ∈ S.awaySpace k R
    rw [A.translates]
    exact S.inside_stable k R g (insideBasis k hb (V x))
  projects g x := Subtype.ext (A.translates (enter L ι k g) x)

end ProductProjection

end BUFM.Control.Panel

end
end


-- Positive.ProjectedCoweight
section



/-! # Comparison of the two coweight normalizations -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

omit [Fact p.Prime] [Algebra O F] in
theorem adjusted_value (P : Parameters J O p j) (k : J) (e : ι ≃o Fin n)
    (T : ℕ → Matrix (A i) (A i) F) (a : ι) (t : Bool) :
    Cover.CoweightValue (T := A) (i := i) (P.coweights ι) (k,a)
      (fun y ↦ T (width e a y)) t = adjusted (P.q k) T (width e a t) := by
  change (P.q k : Matrix (A i) (A i) F) ^ Alcove.exponent a t * T _ = _
  rw [width_exp e,adjusted,Algebra.smul_def,map_pow,map_natCast]

end BUFM.Control.Panel

end
end


-- Positive.AllMonomials
section


/-! # A constituent is stable under the entire monomial and unit actions -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

open Levels
variable {R : ProductGroup L ι →* Module.End F W}
    (hb : FixedChart (R.comp (kernelGroup S.χ).subtype) b)

namespace ProductProjection
variable (A : ProductProjection Q V R b)

omit [Fintype J] [Fact p.Prime] [DecidableEq J] in
theorem descend (hi : Function.Injective b) (t : Module.End O (Y → O)) (u : Module.End F W)
    (ht : ∀ x, b (V (t x)) = u (b (V x))) :
    ∃ B : Module.End F (Z → F), ∀ x, V (t x) = B (V x) := by
  obtain ⟨a,ha⟩ := LinearMap.exists_leftInverse_of_injective b (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨a.comp (u.comp b),fun x ↦ ?_⟩
  change V (t x) = a (u (b (V x)))
  rw [← ht]
  exact (LinearMap.congr_fun ha (V (t x))).symm

include A hb hk in
theorem monomial (X : J → Element ι) :
    ∃ B : Module.End F (Z → F), ∀ x, V (S.atlas.op hk X x) = B (V x) := by
  obtain ⟨I,f,C,_,_,h⟩ := Classical.choose_spec (S.atlas.exists_op hk X)
  apply descend hb.inj _ (∑ i, R (C.reps i))
  intro x
  have he : (fun m ↦ algebraMap O F (S.atlas.op hk X x (Q.π m))) =
      ∑ i, productTranslate Q (C.reps i) x := by
    funext m
    rw [Atlas.op,h,map_sum,Finset.sum_apply]
    rfl
  rw [← A.original,he,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ A.translates _ _

include A hb in
theorem units [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    (d : GroupOf (J × ι) (p^(2*j))) :
    ∃ B : Module.End F (Z → F), ∀ x, V (shift d x) = B (V x) := by
  obtain ⟨g,rfl⟩ := S.atlas.onto d
  apply descend hb.inj _ (R g.val)
  intro x
  have he : (fun m ↦ algebraMap O F (shift (S.χ g) x (Q.π m))) =
      productTranslate Q g.val x := by
    funext m
    rw [productTranslate,ha]
    rfl
  rw [← A.original,he,A.translates]

end ProductProjection

end BUFM.Control.Panel

end
end


-- Positive.ClassicalFactor
section



/-! # A local factor before the automorphic projector is applied -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

omit [Fintype ι] [LinearOrder ι] in
theorem value_nonzero {B : Type u} [Group B] (χ : ι → B →* F) (f : B) (v : ι) :
    χ v f ≠ 0 := ((Group.isUnit f).map (χ v)).ne_zero

/-- The input to the auxiliary calculation on an automorphic constituent.
All actions here are group actions on functions or on smooth representations. -/
structure ClassicalFactor (S : Levels P L ι) (k : J) (Q : Level M Y)
    (V : (Y → O) →ₗ[O] (Z → F)) (ρ : G →* Matrix ι ι F) (φ τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  depth : 0 < j
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  χ : ι → Weil →* F
  f : Weil
  u : Weil
  frob : π f = φ
  inertia : π u = τ
  comparison : Monodromy.Data ρ π χ
  n : ℕ
  D : Frame (L k) ι n
  calibrated : Calibrated S D
  w : F
  principal : InductionDatum S k D w (algebraMap O F (P.twist k).val)
  geometric : principal.Graded (fun v ↦ χ v u)
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  r : localGL L ι k →* Module.End F W
  inducing : principal.FromPrincipal (x := fun v ↦ χ v f) (value_nonzero χ f) r
  b : (Z → F) →ₗ[F] W
  basis : FixedChart (r.comp (S.localLevel k).subtype) b
  projection : LocalProjection Q V r b

attribute [instance] ClassicalFactor.gw ClassicalFactor.add ClassicalFactor.mod

include hk ha in
theorem ClassicalFactor.local (C : ClassicalFactor S k Q (V₀ i) ρ φ τ) :
    Cover.LocalOnFull (P.coweights ι) (S.atlas.op hk) V₀ (fun _ ↦ ρ) i k φ τ := by
  letI := C.zero
  letI := C.top
  letI := C.group
  obtain ⟨T,U,hm,he,hi⟩ := C.principal.on_invariants C.depth C.geometric
    (x := fun v ↦ C.χ v C.f) (value_nonzero C.χ C.f) (value_nonzero C.χ C.u) C.inducing C.basis
  refine ⟨C.Weil,C.gw,C.π,C.χ,C.f,C.u,uniformOp C.D (P.q k) _ T,U,
    (fun a t ↦ T (width C.D.e a t)),C.frob,C.inertia,⟨C.comparison⟩,?_,?_,?_,hi⟩
  · exact LocalProjection.positive hk ha C.projection hm
  · intro a
    rw [adjusted_value,adjusted_value]
    exact he a
  exact LocalProjection.diagonal ha C.projection hm C.calibrated

end BUFM.Control.Panel

end
end


-- Positive.LocalConstituent
section



/-! # The auxiliary factor of a global automorphic constituent -/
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

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

structure LocalConstituent (H : ResidueMaps Z₀ P L) (k : J)
    (R : ProductGroup L ι →* Module.End F W) (ρ : G →* Matrix ι ι F) (φ τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  depth : 0 < j
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  χ : ι → Weil →* F
  f : Weil
  u : Weil
  frob : π f = φ
  inertia : π u = τ
  comparison : Monodromy.Data ρ π χ
  n : ℕ
  D : Frame (L k) ι n
  unit : (L k).residueUnits D.unit = H.unit k
  w : F
  principal : InductionDatum (H.chars.levels ι) k D w (algebraMap O F (P.twist k).val)
  geometric : principal.Graded (fun v ↦ χ v u)
  inducing : principal.FromPrincipal (x := fun v ↦ χ v f) (value_nonzero χ f)
    ((H.chars.levels ι).inside k R)

attribute [instance] LocalConstituent.gw

def LocalConstituent.factor (C : LocalConstituent H k R ρ φ τ)
    (hb : FixedChart (R.comp (kernelGroup (H.chars.levels ι).χ).subtype) b)
    (e : ProductProjection Q V R b) :
    ClassicalFactor (H.chars.levels ι) k Q V ρ φ τ where
  zero := C.zero
  top := C.top
  group := C.group
  depth := C.depth
  Weil := C.Weil
  π := C.π
  χ := C.χ
  f := C.f
  u := C.u
  frob := C.frob
  inertia := C.inertia
  comparison := C.comparison
  n := C.n
  D := C.D
  calibrated := of_reciprocity H C.unit
  w := C.w
  principal := C.principal
  geometric := C.geometric
  W := (H.chars.levels ι).awaySpace k R
  r := (H.chars.levels ι).inside k R
  inducing := C.inducing
  b := Levels.insideBasis k hb
  basis := Levels.insideChart k hb
  projection := e.restrictAt k hb

end BUFM.Control.Panel

end
end


-- Positive.FixedSummands
section



/-! # Restriction of automorphic subspaces to a compact open level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
open Jacquet
variable {F M Y I H : Type u} [Field F] [Group H] [MulAction H M]
    {P : Level M Y} {D : Subgroup H} {V : I → Submodule F (M → F)}
    {i j : I} {x : M → F}

def translation (M F : Type u) [Field F] {H : Type u} [Group H] [MulAction H M] :
    H →* Module.End F (M → F) where
  toFun g := pull F (fun x ↦ g⁻¹ • x)
  map_one' := by ext f x; simp [pull]
  map_mul' g h := by ext f x; simp [pull,mul_smul]

theorem injective (P : Level M Y) : Function.Injective (pull F P.π) := by
  intro x y he
  funext a
  obtain ⟨z,rfl⟩ := P.onto a
  exact congrFun he z

def restricted (P : Level M Y) (V : I → Submodule F (M → F)) (i : I) :=
  (V i).comap (pull F P.π)

structure AtLevel (P : Level M Y) (D : Subgroup H) (V : I → Submodule F (M → F)) : Prop where
  stable : ∀ i g x, x ∈ V i → translation M F (g : H) x ∈ V i
  indep : iSupIndep V
  total : ∀ y, pull F P.π y ∈ iSup V
  fixed : ∀ g : D, ∀ m, P.π (g.val⁻¹ • m) = P.π m
  descends : ∀ i x, x ∈ V i → (∀ g : D, translation M F g.val x = x) →
    x ∈ LinearMap.range (pull F P.π)

namespace AtLevel
variable (A : AtLevel P D V)
include A

theorem pull_fixed (g : D) (y : Y → F) :
    translation M F g.val (pull F P.π y) = pull F P.π y := by
  funext m
  exact congrArg y (A.fixed g m)

theorem complete : (⨆ i, restricted P V i) = ⊤ := by
  refine (family A.indep).exhaustive A.total ?_ (injective P)
  intro i y
  refine A.descends i _ ((family A.indep).range _ _) (fun g ↦ ?_)
  rw [← (family A.indep).commutes _ (fun j ↦ A.stable j g.val) i (A.total y), A.pull_fixed]

theorem independent : iSupIndep (restricted P V) :=
  (family A.indep).independent (injective P)

end AtLevel

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.OldProjection
section



/-! # Comparing the two local depths for an old type -/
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

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

abbrev oldIndex (p j : ℕ) : p^j ∣ p^(2*j) := pow_dvd_pow _ (by omega)

def Levels.oldMap (S : Levels P L ι) : S.U →* GroupOf (J × ι) (p^j) :=
  (reductionMap _ (oldIndex p j)).comp S.χ

omit [Fintype J] [Fact p.Prime] in
theorem Calibrated.old (hc : Calibrated S D) (i : ι) :
    S.oldMap ⟨_,S.diagonal_mem D i⟩ = generator (p^j) (k,i) := by
  rw [Levels.oldMap,MonoidHom.comp_apply,hc.read,reduce_basis]

variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : localGL L ι k →* Module.End F V}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V}

/-- Restriction to the factor at k, leaving all other factors trivial. -/
def atFactor (k : J) : GroupOf (J × ι) (p^j) →* GroupOf (J × ι) (p^j) where
  toFun d a := if a.1 = k then d a else 1
  map_one' := by funext a; simp
  map_mul' := by
    intro d e
    funext a
    by_cases ha : a.1 = k <;> simp [ha]

omit [Fintype J] [Fact p.Prime] [Fintype ι] in
theorem atFactor_generator (k : J) (i : ι) :
    atFactor k (generator (p^j) (k,i)) = generator (p^j) (k,i) := by
  funext a
  by_cases ha : a.1 = k
  · simp [atFactor,ha]
  have ne : a ≠ (k,i) := fun h ↦ ha (congrArg Prod.fst h)
  simp [atFactor,ha,generator,ne]

def HasOldType (S : Levels P L ι) (k : J)
    (r : localGL L ι k →* Module.End F V) (v : V)
    (z : GroupOf (J × ι) (p^j) →* F) :=
  ∀ g : S.U, r (g.val k) v = z (atFactor k (S.oldMap g)) • v

omit [Fintype J] [Fact p.Prime] in
theorem HasOldType.fixed (h : HasOldType S k r v z) (g : S.localLevel k) :
    r g.val v = v := by
  obtain ⟨_,⟨b,hb,rfl⟩,hg⟩ := g.prop
  change S.χ b = 1 at hb
  rw [← hg]
  change r (b.val k) v = v
  rw [h,Levels.oldMap,MonoidHom.comp_apply,hb,map_one,map_one,map_one,one_smul]

omit [Fintype J] [Fact p.Prime] in
theorem HasOldType.eigen (h : HasOldType S k r v z) (hc : Calibrated S D) (i : ι) :
    r (D.δ i) v = z (generator (p^j) (k,i)) • v := by
  have ht := h ⟨_,S.diagonal_mem D i⟩
  rw [hc.old,atFactor_generator] at ht
  change r (project L ι k (enter L ι k (D.δ i))) v = _ at ht
  rw [project_enter] at ht
  exact ht

end BUFM.Control.Panel

end
end


-- Positive.FixedLevelCoordinates
section


/-! # Fixed vectors and the coordinates of a level summand -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
open Jacquet
variable {F M Y I H : Type u} [Field F] [Group H] [MulAction H M]
    {P : Level M Y} {D : Subgroup H} {V : I → Submodule F (M → F)}
    {i j : I} {x : M → F}

namespace AtLevel
variable (A : AtLevel P D V) {E : Type u} [Fintype E] [DecidableEq E]
    {T : E → Type u} {S : FiniteSpectrum Y E T F} {r : E → I}
    {e : E}

def action (A : AtLevel P D V) (i : I) : H →* Module.End F (V i) where
  toFun g := ((translation M F g).comp (V i).subtype).codRestrict _
    (fun x ↦ A.stable i g x.val x.prop)
  map_one' := by
    ext1 x
    apply Subtype.ext
    exact congrArg (fun d : Module.End F (M → F) ↦ d x.val) (map_one (translation M F (H:=H)))
  map_mul' g h := by
    ext1 x
    apply Subtype.ext
    exact congrArg (fun d : Module.End F (M → F) ↦ d x.val) (map_mul (translation M F) g h)

variable (a : ∀ e, Set.range (S.inc e) = (restricted P V (r e) : Set (Y → F)))

def lift (e : E) : (T e → F) →ₗ[F] (V (r e)) :=
  ((pull F P.π).comp (S.inc e)).codRestrict _ (fun v ↦ by
    change S.inc e v ∈ (restricted P V (r e) : Set (Y → F))
    rw [← a e]
    exact ⟨v,rfl⟩)

omit [Fintype E] in
theorem chart (e : E) : FixedChart ((A.action (r e)).comp D.subtype) (lift a e) := by
  refine ⟨fun x y h ↦ S.injective e (injective P (congrArg Subtype.val h)),?_⟩
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩ g
    exact Subtype.ext (A.pull_fixed g (S.inc e v))
  · intro x hx
    obtain ⟨y,hy⟩ := A.descends _ x.val x.prop (fun g ↦ congrArg Subtype.val (hx g))
    have hh : y ∈ (restricted P V (r e) : Set (Y → F)) :=
      (show pull F P.π y ∈ V (r e) from hy.symm ▸ x.prop)
    rw [← a e] at hh
    obtain ⟨v,rfl⟩ := hh
    exact ⟨v,Subtype.ext hy⟩

end AtLevel

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.OldSingleFactor
section


/-! # Reading one factor of the full old character -/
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

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

omit [Fintype J] [Fact p.Prime] in
def Levels.singleton (S : Levels P L ι) (k : J) (u : S.U) : S.U := by
  refine ⟨enter L ι k (u.val k), (S.membership _).mpr ?_⟩
  intro i
  rw [enter,MonoidHom.mulSingle_apply]
  by_cases he : i = k
  · subst i
    rw [Pi.mulSingle_eq_same]
    exact entries u k
  rw [Pi.mulSingle_eq_of_ne he]
  exact Place.ordinary_one _

omit [Fintype J] [Fact p.Prime] in
theorem Levels.read_one (S : Levels P L ι) (k : J) (u : S.U) :
    S.χ (S.singleton k u) = atFactor k (S.χ u) := by
  funext ⟨i,a⟩
  change S.χ _ _ = if i = k then S.χ u (i,a) else 1
  by_cases he : i = k
  · subst i
    obtain ⟨x,hx⟩ := (entries u k).1 a
    have hd : ((S.singleton k u).val k).val a a = x.val.val := by
      change (enter L ι k (u.val k) k).val a a = x.val.val
      rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same,hx]
    rw [if_pos rfl,S.read _ _ _ x hd,S.read u _ _ x hx]
  have hd : ((S.singleton k u).val i).val a a = 1 := by
    change (enter L ι k (u.val k) i).val a a = 1
    rw [enter,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_of_ne he,Units.val_one,Matrix.one_apply_eq]
  rw [if_neg he,S.read _ _ _ 1 hd,map_one,map_one]

omit [Fintype J] [Fact p.Prime] in
theorem Levels.filter_old (S : Levels P L ι) (k : J) (u : S.U) :
    S.oldMap (S.singleton k u) = atFactor k (S.oldMap u) := by
  rw [oldMap,MonoidHom.comp_apply,S.read_one]
  funext ⟨i,a⟩
  by_cases he : i = k <;> simp [reductionMap,atFactor,he]

end BUFM.Control.Panel

end
end


-- Positive.ProjectionOnLevel
section


/-! # Agreement of global and finite-level projections -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
open Jacquet
variable {F M Y I H : Type u} [Field F] [Group H] [MulAction H M]
    {P : Level M Y} {D : Subgroup H} {V : I → Submodule F (M → F)}
    {i j : I} {x : M → F}

namespace AtLevel
variable (A : AtLevel P D V) {E : Type u} [Fintype E] [DecidableEq E]
    {T : E → Type u} {S : FiniteSpectrum Y E T F} {r : E → I}
    {e : E}

variable (a : ∀ e, Set.range (S.inc e) = (restricted P V (r e) : Set (Y → F)))
    (hr : Function.Injective r)

omit [Fintype E] in
theorem has (e : E) (v : T e → F) (a : ∀ e,
    Set.range (S.inc e) = (restricted P V (r e) : Set (Y → F))) :
    pull F P.π (S.inc e v) ∈ V (r e) := (lift a e v).prop

def slice (A : AtLevel P D V) (i : I) : (M → F) →ₗ[F] (V i) :=
  ((family A.indep).proj i).codRestrict _ ((family A.indep).range i)

include hr a in
theorem slice_eq (e : E) (y : Y → F) :
    A.slice (r e) (pull F P.π y) = lift a e (S.proj e y) := by
  apply Subtype.ext
  change (family A.indep).proj (r e) (pull F P.π y) = pull F P.π (S.inc e (S.proj e y))
  conv => lhs; rw [← S.total y]
  rw [map_sum,map_sum,sum_eq_single_of_mem e (mem_univ _) (fun j _ h ↦ ?_)]
  · exact (family A.indep).here _ _ (has _ _ a)
  exact (family A.indep).other _ (r j) (fun he ↦ h (hr he)) _ (has _ _ a)

include hr a in
theorem translates (e : E) (g : H) (y : Y → F) :
    A.slice (r e) (translation M F g (pull F P.π y)) =
      A.action (r e) g (lift a e (S.proj e y)) := by
  rw [← A.slice_eq a hr]
  exact Subtype.ext ((family A.indep).commutes _ (fun j ↦ A.stable j g) _ (A.total y))

end AtLevel

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.OldFactorVector
section


/-! # Projection of a global eigenvector to one irreducible factor -/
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

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

/-- Matrix coefficients in the factors away from k separate vectors
in a direct sum of tensor products with the fixed local factor r. -/
structure SeparatingFactors (k : J) (R : ProductGroup L ι →* Module.End F W)
    (r : localGL L ι k →* Module.End F V) where
  I : Type u
  f : I → W →ₗ[F] V
  commute : ∀ i g v, f i (R (enter L ι k g) v) = r g (f i v)
  separate : ∀ v, (∀ i, f i v = 0) → v = 0

def OldEigen (S : Levels P L ι) (R : ProductGroup L ι →* Module.End F W)
    (w : W) (z : GroupOf (J × ι) (p^j) →* F) :=
  ∀ g : S.U, R g.val w = z (S.oldMap g) • w

omit [Fact p.Prime] [Fintype J] in
theorem OldEigen.local (h : OldEigen S R w z) (hw : w ≠ 0) (E : SeparatingFactors k R r) :
    ∃ v, v ≠ 0 ∧ HasOldType S k r v z := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (E.separate w) hw)
  refine ⟨E.f i w,hi,fun g ↦ ?_⟩
  rw [← E.commute]
  change E.f i (R (S.singleton k g).val w) = _
  rw [h,map_smul,S.filter_old]

end BUFM.Control.Panel

end
end
