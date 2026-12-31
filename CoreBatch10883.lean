import Lean
import Verify
import CoreBatch10880


-- MovingFiltration
section





/-! # Specialization of the moving filtration from a single label -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

/-- Transport a subspace through a field automorphism. -/
def space (P : Submodule E (U → E)) : Submodule E (U → E) where
  carrier := { x | τ.symm ∘ x ∈ P }
  add_mem' {x y} hx hy := by
    change τ.symm ∘ (x + y) ∈ P
    rw [show τ.symm ∘ (x + y) = (τ.symm ∘ x)+(τ.symm ∘ y) by ext; simp]
    exact P.add_mem hx hy
  zero_mem' := by
    change τ.symm ∘ (0 : U → E) ∈ P
    rw [show τ.symm ∘ (0 : U → E) = 0 by ext; simp]
    exact P.zero_mem
  smul_mem' c x hx := by
    change τ.symm ∘ (c • x) ∈ P
    rw [show τ.symm ∘ (c • x) = (τ.symm c) • (τ.symm ∘ x) by ext; simp]
    exact P.smul_mem _ hx

theorem mem_space (x : U → E) (P : Submodule E (U → E)) :
    x ∈ space τ P ↔ τ.symm ∘ x ∈ P := Iff.rfl

theorem comp_mul [Fintype U] (M : Matrix U U E) (x : U → E) :
    τ ∘ (M *ᵥ x) = τ.toRingHom.mapMatrix M *ᵥ (τ ∘ x) := by
  ext i
  simp [mulVec,dotProduct]


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

theorem unmap_mul [Fintype U] (M M' : Matrix U U E)
    (h : M' = τ.toRingHom.mapMatrix M) (x : U → E) :
    τ.symm ∘ (M' *ᵥ x) = M *ᵥ (τ.symm ∘ x) := by
  rw [comp_mul, h, show τ.symm.toRingHom.mapMatrix (τ.toRingHom.mapMatrix M) = M by
    ext i j; simp]

theorem changeRange [Fintype U] (M M' : Matrix U U E)
    (h : M' = τ.toRingHom.mapMatrix M) (x : U → E) :
    x ∈ LinearMap.range M'.mulVecLin ↔ τ.symm ∘ x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(unmap_mul τ M M' h y).symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨τ ∘ y,?_⟩
    change M' *ᵥ _ = _
    rw [h,← comp_mul,← mulVecLin_apply,hy]
    ext; simp


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

abbrev fil (j : ℤ) := space τ (T.fil j)

def arrow (j : ℤ) : fil τ T j →ₗ[E] (V → E) where
  toFun x := τ ∘ T.symbol j ⟨τ.symm ∘ x.val,x.property⟩
  map_add' x y := by
    have h : (⟨τ.symm ∘ (x+y).val,(x+y).property⟩ : T.fil j) =
        ⟨τ.symm ∘ x.val,x.property⟩ + ⟨τ.symm ∘ y.val,y.property⟩ := by ext; simp
    rw [h,map_add]
    ext; simp
  map_smul' c x := by
    have h : (⟨τ.symm ∘ (c • x).val,(c • x).property⟩ : T.fil j) =
        τ.symm c • ⟨τ.symm ∘ x.val,x.property⟩ := by ext; simp
    rw [h,map_smul]
    ext; simp


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

theorem recover (j : ℤ) (x : fil τ T j) :
    τ.symm ∘ arrow τ T j x = T.symbol j ⟨τ.symm ∘ x.val,x.property⟩ := by
  change τ.symm ∘ (τ ∘ _) = _
  ext; simp

theorem exact_arrow (j : ℤ) (x : fil τ T j) :
    arrow τ T j x = 0 ↔ x ∈ nextPart (fil τ T) j := by
  let y : T.fil j := ⟨τ.symm ∘ x.val,x.property⟩
  have e : arrow τ T j x = 0 ↔ T.symbol j y = 0 := by
    rw [show T.symbol j y = _ from (recover τ T j x).symm]
    exact ⟨fun h ↦ by rw [h]; ext; simp,fun h ↦ by
      ext i
      apply τ.symm.injective
      exact (congrFun h i).trans (map_zero τ.symm).symm⟩
  rw [e]
  change (T.graded j ((nextPart T.fil j).mkQ y)).val = 0 ↔ y ∈ nextPart T.fil j
  rw [Submodule.coe_eq_zero, map_eq_zero_iff _ (T.graded j).injective]
  exact Submodule.Quotient.mk_eq_zero _


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

include hd in
theorem range_arrow (j : ℤ) :
    LinearMap.range (arrow τ T j) = LinearMap.range (g'.mapMatrix (B'.d j)).mulVecLin := by
  ext x
  rw [changeRange τ _ _ (hd j)]
  constructor
  · rintro ⟨y,rfl⟩
    rw [recover]
    exact (T.graded j ((nextPart T.fil j).mkQ _)).property
  · intro hx
    obtain ⟨u,hu⟩ := (T.graded j).surjective ⟨_,hx⟩
    obtain ⟨y,rfl⟩ := (nextPart T.fil j).mkQ_surjective u
    have h : τ.symm ∘ (τ ∘ y.val) = y.val := by ext; simp
    let z : fil τ T j := ⟨τ ∘ y.val, (mem_space τ _ _).mpr (h.symm ▸ y.property)⟩
    have hz : (⟨τ.symm ∘ z.val,z.property⟩ : T.fil j) = y := Subtype.ext h
    refine ⟨z,?_⟩
    have e : τ.symm ∘ arrow τ T j z = τ.symm ∘ x := by
      rw [recover,hz]
      exact congrArg Subtype.val hu
    exact funext fun i ↦ τ.symm.injective (congrFun e i)


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

def graded (j : ℤ) :
    (fil τ T j ⧸ nextPart (fil τ T) j) ≃ₗ[E] LinearMap.range (g'.mapMatrix (B'.d j)).mulVecLin :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker (arrow τ T j)) (by
    ext x; exact (exact_arrow τ T j x).symm)).trans
      ((arrow τ T j).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (range_arrow τ T hd j)))

include hd in
theorem graded_mk (j : ℤ) (x : fil τ T j) :
    (graded τ T hd j ((nextPart (fil τ T) j).mkQ x)).val = arrow τ T j x := by
  rfl


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

/-- Conjugate an equivariant comparison on the successive quotients.
The filtration is carried along, with no splitting chosen. -/
def change (ha : ∀ h, a' h = τ.toRingHom.mapMatrix (a h))
    (hb : ∀ h, g'.mapMatrix (B'.a h) = τ.toRingHom.mapMatrix (g.mapMatrix (B.a h))) :
    Comparison a' B' g' where
  fil := fil τ T
  decreasing _ _ h _ hx := T.decreasing h hx
  stable j h x hx := by
    rw [fil,mem_space,unmap_mul τ _ _ (ha h)]
    exact T.stable j h _ hx
  graded := graded τ T hd
  natural j h x hx := by
    rw [graded_mk,graded_mk]
    apply funext
    intro i
    apply τ.symm.injective
    change (τ.symm ∘ _) i = (τ.symm ∘ _) i
    rw [recover,unmap_mul τ _ _ (hb h),recover]
    have e : ∀ y : T.fil j, y.val = a h *ᵥ (τ.symm ∘ x) →
        T.symbol j y = g.mapMatrix (B.a h) *ᵥ T.symbol j ⟨τ.symm ∘ x,hx⟩ := by
      intro y hy
      have hy' : y = ⟨_,T.stable j h _ hx⟩ := Subtype.ext hy
      rw [hy']
      exact T.natural j h _ hx
    exact congrFun (e _ (unmap_mul τ _ _ (ha h) x)) i


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 780000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Conjugate
variable (τ : E ≃+* E) {U : Type u}

variable {A' : Type u} [CommRing A']
    {a' : H →* Matrix W W E} {B' : HodgeAction H V A'} {g' : A' →+* E}
    (T : Comparison a B g)
    (hd : ∀ j, g'.mapMatrix (B'.d j) = τ.toRingHom.mapMatrix (g.mapMatrix (B.d j)))

open BUFM.Periods.Weil.RationalDescent.Trivialization.Copies
open scoped TensorProduct

theorem flags {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Fintype U] (b s : L →+* E) (h : ∀ y, τ (b y) = s y)
    (P : Submodule L (L ⊗[K] (U → K))) :
    space τ (flag b P) = flag s P := by
  have sub : ∀ (ρ : E ≃+* E) (f g : L →+* E), (∀ y, ρ (f y) = g y) →
      flag g P ≤ space ρ (flag f P) := by
    intro ρ f g he
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,mem_space]
    apply Submodule.subset_span
    refine ⟨x,hx,?_⟩
    ext i
    simp only [Function.comp_apply,← he,RingEquiv.symm_apply_apply]
  refine le_antisymm (fun x hx ↦ ?_) (sub τ b s h)
  have h' : ∀ y, τ.symm (s y) = b y := fun y ↦ by rw [← h, RingEquiv.symm_apply_apply]
  have e := (mem_space _ _ _).mp (sub τ.symm s b h' ((mem_space _ _ _).mp hx))
  rwa [show τ.symm.symm ∘ (τ.symm ∘ x) = x by ext; simp] at e


end Conjugate
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000

omit [FiniteDimensional ℚ_[p] K₀] in
theorem extend (s : B.L →ₐ[ℚ_[p]] E) :
    ∃ τ : E ≃ₐ[ℚ_[p]] E, ∀ y, τ (B.base y) = s y := by
  letI := B.base.toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] B.L E := IsScalarTower.of_algebraMap_eq
    (fun x ↦ (B.base.commutes x).symm)
  let τ := AlgEquiv.ofBijective (s.liftNormal E) (AlgHom.normal_bijective ℚ_[p] E E _)
  exact ⟨τ, fun y ↦ s.liftNormal_commutes E y⟩


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000

/-- The comparison is postulated only at the original embedding. -/
structure One (B : PlaceData p E K₀) {x : PrimeField.{u} p}
    (hx : IsPrimitiveRoot (via B.embed x) D.m) (hz : IsPrimitiveRoot ζ D.m)
    (hξ : IsPrimitiveRoot ξ₀ D.m) (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L) where
  origin : ZeroFibre (labels D e) B.embed hx (atLabel hz hξ ht Y b B.base).origin
  deRham : Filtered.Comparison (origin.action.comp (symmetry (labels D e) E).subtype)
      (atLabel hz hξ ht Y b B.base).B (atLabel hz hξ ht Y b B.base).point

def One.all (C : One B hx hz hξ ht Y b) : FibreCrystal B hx hz hξ ht Y b where
  origin := C.origin
  deRham s := by
    let τ := (extend s).choose
    have h : ∀ y, τ (B.base y) = s y := (extend s).choose_spec
    refine Filtered.Conjugate.change τ.toRingEquiv C.deRham ?_ ?_ ?_
    · intro j
      ext i k
      exact (h _).symm
    · intro a
      ext i k
      let y := down p (C.origin.a a.val i k)
      change B.embed (algebraMap ℚ_[p] K₀ y) = τ (B.embed (algebraMap ℚ_[p] K₀ y))
      rw [B.embed.commutes,τ.commutes]
    · intro a
      ext i k
      exact (h _).symm


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000

open Weil.RationalDescent.Trivialization.Copies
open scoped TensorProduct

omit [FiniteDimensional ℚ_[p] K₀] in
theorem One.labels (C : One B hx hz hξ ht Y b) (s : B.L →ₐ[ℚ_[p]] E)
    (j : ℤ) :
    letI := B.t.toRingHom.toAlgebra
    ∀ P : Submodule B.L (B.L ⊗[K₀] (C.origin.W → K₀)),
      C.deRham.fil j = flag B.base.toRingHom P →
        ((C.all hz hξ ht Y b).deRham s).fil j = flag s.toRingHom P := by
  letI := B.t.toRingHom.toAlgebra
  intro P hf
  change space (extend s).choose.toRingEquiv (C.deRham.fil j) = _
  rw [hf]
  exact flags _ B.base.toRingHom s.toRingHom (extend s).choose_spec P


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000


open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])


open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} (X : One B hx hz hξ ht Y b)

/-- A single flag identity for each step of the filtration. -/
def first : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := B.t.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := P.full Z hφ
  ∃ C : CoefficientFields.PrimeComparison Z
      (F.wholeTest.comparison (degree_mul p) (degree_fixed B.σ))
      ((down p).toRingHom.mapMatrix X.origin.φ) V₁
      (fun _ : PUnit.{u+1} ↦ B.base.toRingHom)
      (fun _ ↦ X.deRham.fil),
    ∀ a x, value C.e ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (X.origin.a a.val)) *ᵥ x) =
      (U a).mulVecLin.baseChange Z.R (value C.e x)


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000


open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])


open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} (X : One B hx hz hξ ht Y b)

theorem first.all (h : first Z V₁ P hφ U X) :
    primeFibre Z ((X.all hz hξ ht Y b).moving hz hξ ht Y b) V₁ P hφ U := by
  letI := B.t.toRingHom.toAlgebra
  letI := (Z.j.comp (AlgEquiv.refl : Z.F ≃ₐ[ℚ_[p]] Z.F).toAlgHom).toRingHom.toAlgebra
  obtain ⟨C,hC⟩ := h
  exact ⟨{ C with flags := fun s j ↦ X.labels hz hξ ht Y b s j (C.f j) (C.flags PUnit.unit j) }, hC⟩


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)


open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

def oneLabel (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (Y : Ground.Family (labels D e) N)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  letI : Algebra ℚ_[p] (Closure V.D) := (intoClosure (V:=V) κ.toRingHom).toAlgebra
  letI : IsAlgClosure ℚ_[p] (Closure V.D) := field_at_prime κ
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      let B := withEmbedding d₀ R₀ H₀ h₀ (Closure V.D)
      let b := originalSection d₀ (h₀ p) (H₀.all.stable p) (Closure V.D)
      let l := fraction_root (localMap V) (inject_local V) hx
      ∃ C : ReferenceLabel.One B (primitive κ hx B.embed) hz
        (show IsPrimitiveRoot (Units.map (localMap V).toMonoidHom ξ) D.m from
          IsPrimitiveRoot.coe_units_iff.mp l) ht Y b,
        ReferenceLabel.first Z (T.rationalAction J w)
          (deRhamPlace.realize d₀ R₀ H₀ h₀ (Closure V.D) (P₀ w₀))
          (constant_compatibility d₀ R₀ H₀ h₀ (Closure V.D)) (bettiPrime p X l) C


omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] in
theorem oneLabel.specialize (h : T.oneLabel J R₀ H₀ h₀ P₀ κ hx Y ht) :
    T.fixedCrystal J R₀ H₀ h₀ P₀ κ hx Y ht := by
  letI : Algebra ℚ_[p] (Closure V.D) := (intoClosure (V:=V) κ.toRingHom).toAlgebra
  letI : IsAlgClosure ℚ_[p] (Closure V.D) := field_at_prime κ
  intro v a he hm hu w hw
  obtain ⟨C,hC⟩ := h v a he hm hu w hw
  exact ⟨C.all _ _ _ _ _,ReferenceLabel.first.all _ _ _ _ _ _ hC⟩


end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)


open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)


open TateFixed.Inertial
def oneBundle (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        T.fibreHodge J Y ht' (liftCompletion (standardCp p)) s) ∧
      T.smoothFibres J R₀.cris (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.oneLabel J R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'


omit [NumberField N] in
theorem oneBundle.restrict {Y : Ground.Projective.Relative (labels D e) N}
    {T : IntegralStalk X (quadraticSign Q d) p}
    {hn : Nonreal N} {P : LinePaths pr D.m}
    (h : T.oneBundle R₀ H₀ h₀ P₀ hn P Y) :
    T.bundlePeriods R₀ H₀ h₀ P₀ hn P Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := h w Q' hr hdeg hs t ht
  exact ⟨hY,hF,fun κ _ hx ↦ oneLabel.specialize _ _ _ _ _ _ _ _ _ _ (hG κ hx)⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective
inductive ReferenceFermatData (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (O : Operators e hz) (hb : O.boundaryInvariants)
    (hp : O.LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R O Q 2, F.full.fermatFibre.atFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres O.j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz O.j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R O Q ℓ, F.full.fermatFibre.atFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.oneBundle R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem ReferenceFermatData.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    ReferenceFermatData R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      ComplexFermatData R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,O,hb,hp,hi,h₂,C,hC,b,hb'⟩
  refine .sheaves R O hb hp hi h₂ ⟨C,hC,b,?_⟩
  intro D₀ ℓ _ hl hn' hm
  obtain ⟨F,hF,hS,hP⟩ := hb' ℓ hl hn' hm
  exact ⟨F,hF,hS,IntegralStalk.oneBundle.restrict _ _ _ _ hP⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def SingleLabelData (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      ReferenceFermatData F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e



theorem SingleLabelData.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : SingleLabelData T H) : WithComplexFermatFibre T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact ReferenceFermatData.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_one_de_rham_label : Boston.Inertial.{u,u} :=
  torsion_from_a_common_attachment d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem away_from_one_de_rham_label : Boston.FiniteImage.{u,u} :=
  away_from_a_common_attachment d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem statements_from_one_de_rham_label : Boston.FullResults.{u} :=
  statements_from_a_common_attachment d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem witt_from_one_de_rham_label : Deformation.FullWittCorollary.{u} :=
  witt_from_a_common_attachment d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end


-- OneLocalCriterion
section





/-! # One local filtered module criterion for both realizations -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

/-- One rank-positive filtered module criterion at an arbitrary finite
extension inside the fixed algebraic closure. Both period maps induce
the same map on its actual maximal unramified subfield. -/
def LocalCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) →
    (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))) →
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.test p (-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))
        (copyOp (frobenius D)) i l (step P W) σ (degree p)


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

/-- The completed global field with its chosen position in the fixed
absolute algebraic closure. -/
def atLocal :
    letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
    letI := structureMap v
    localField v →ₐ[ℚ_[p]] A p :=
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  d.i.F.val.comp ((copy ℚ_[p] d.i.F).toAlgHom.comp (identifyLocal d).toAlgHom)

theorem local_maximal :
    letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
    letI := structureMap v
    ∀ y, atLocal d y ∈ maximalUnramified p ↔ ∃ x, completionOver d hB x = y := by
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  intro y
  constructor
  · intro hy
    let z : unramified d.i.F := ⟨_,(identifyLocal d y).down.property,hy⟩
    refine ⟨ULift.up z,?_⟩
    exact (identifyLocal d).symm_apply_apply y
  · rintro ⟨x,rfl⟩
    change ((identifyLocal d ((identifyLocal d).symm (localInclusion d hB x))).down).val ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact x.down.property.2


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

theorem LocalCriterion.places (H : LocalCriterion P W) (ha : agrees P) :
    positiveSemistable d hB h P W ha := by
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := d.i.finite
  letI : FiniteDimensional ℚ_[p] (localField v) :=
    Module.Finite.equiv (((identifyLocal d).trans (copy ℚ_[p] d.i.F)).symm.toLinearEquiv)
  letI := overConstants d hB P
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  have hσ : ∀ x, copyOp (frobenius D) (C ((localPeriods hB d).j x)) =
      C ((localPeriods hB d).j (constantOperator d hB h x)) := fun x ↦
    (restrict_frobenius D _).trans (congrArg Polynomial.C (operator_identifies d hB h x)).symm
  have q := H (atLocal d) (completionOver d hB) (localPeriods hB d).j (constantOperator d hB h)
    (local_maximal d hB) hσ
  have hc : (Polynomial.C.comp (localPeriods hB d).j.toRingHom).toAlgebra =
      (inferInstance : Algebra (localPeriods hB d).F (Polynomial (localPeriods hB d).R)) :=
    Algebra.algebra_ext _ _ (fun x ↦ (Polynomial.algebraMap_apply x).symm)
  rw [hc] at q
  exact q (overPolynomial d hB P) (overLocal d hB P ha) (fun _ ↦ rfl) (fun _ ↦ rfl)


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

variable {F : Type u} [Field F] [Algebra ℚ_[p] F] (α : F ≃ₐ[ℚ_[p]] A p)
    (E : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1400000

omit [FiniteDimensional ℚ_[p] E] in
theorem label_maximal (Q : ScalarPeriods.{u} D) (y : E) :
    (α.toAlgHom.comp E.val) y ∈ maximalUnramified p ↔
      ∃ x : (absoluteConstants Q α E).K₀, (absoluteConstants Q α E).K₀.val x = y := by
  constructor
  · intro hy
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact (absoluteConstants Q α E).unramified x

theorem LocalCriterion.labels (H : LocalCriterion P W)
    (hs : senRational) (hf : completedFixed p) :
    (absoluteConstants (W.asPeriods hs hf) α E).semistableTest (W.asValuation hs hf) := by
  let J := absoluteConstants (W.asPeriods hs hf) α E
  letI : Algebra J.K₀ P.Y := J.over
  exact H (α.toAlgHom.comp E.val) J.K₀.val J.j J.σ (label_maximal α E (W.asPeriods hs hf)) J.base
    J.periodMap J.algebraicMap (fun _ ↦ rfl) (fun _ ↦ rfl)


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]



structure LocalPeriods (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.LocalCriterion (T.family.field p) (T.family.order p)
  ratios : ∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios
  lubinTate : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    separatePeriod T.family.base.rings.periods Y V₀

theorem LocalPeriods.solutions {T : Ground.Rings.{u}} (H : LocalPeriods T) :
    SemistableComparisons T where
  places := by
    intro H₀ h₀ m p _ K _ _ v
    exact Shared.LocalCriterion.places (Rational.position v) (h₀ p)
      (H₀.all.stable p) _ _ (H.criterion p) (m.unramified p)
  labels := by
    intro p _ hs hf Y V₀ V _ γ
    letI := Valued.mk' γ.A.valuation
    letI := fieldStructure V
    intro α E _ _
    exact Shared.LocalCriterion.labels _ _ α E (H.criterion p) hs hf

theorem LocalPeriods.both {T : Ground.Rings.{u}} (H : LocalPeriods T) :
    PeriodComparisons T :=
  ⟨H.solutions,H.ratios,H.lubinTate⟩


end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end


noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.LocalPeriods (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_one_local_criterion : Boston.Inertial.{u,u} :=
  torsion_from_one_de_rham_label d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.both hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_one_local_criterion : Boston.FiniteImage.{u,u} :=
  away_from_one_de_rham_label d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.both hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_one_local_criterion : Boston.FullResults.{u} :=
  statements_from_one_de_rham_label d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.both hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_one_local_criterion : Deformation.FullWittCorollary.{u} :=
  witt_from_one_de_rham_label d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.both hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
