import CoreBatch10393


-- Positive.EqualityOfTheHodgeDegreeForAnInducedFiltration
section


/-! # Dimensions of the graded pieces and the Hodge degree -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

theorem dimension_sub {A X Y : Submodule L (L ⊗[K] V)} [FiniteDimensional K V]
    (hXY : Y ≤ X) :
    Coefficient.Source.AllSteps.size A X Y = finrank L ↥(A ⊓ X) - finrank L ↥(A ⊓ Y) := by
  have hr : A ⊓ Y ≤ A ⊓ X := inf_le_inf_left _ hXY
  have hh := Submodule.finrank_quotient_add_finrank (R:=L) (M:=↥(A ⊓ X)) ((A ⊓ Y).submoduleOf (A ⊓ X))
  rw [(Submodule.submoduleOfEquivOfLe hr).finrank_eq] at hh
  unfold Coefficient.Source.AllSteps.size
  exact Nat.eq_sub_of_add_eq hh

theorem hodge_image [FiniteDimensional K V] (hf : Antitone f) (B : Submodule K C) :
    hodge (steps C f) B = hodge f (B.map C.subtype) := by
  refine finsum_congr (fun j ↦ ?_)
  have hstep : steps C f (j+1) ≤ steps C f j :=
    Submodule.comap_mono (hf (show j ≤ j + 1 by omega))
  rw [dimension_sub hstep,dimension_sub (hf (show j ≤ j + 1 by omega)),dims C,dims C]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.IdentifyingStableSubspacesAndTheirSemilinearDeterminants
section



/-! # The Newton number of a subspace inside a stable subobject -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (hp : ∀ x y, ψ (x+y) = ψ x + ψ y) (hs : ∀ a x, ψ (a • x) = σ a • ψ x)
    {α : Type w} [Fintype α] [DecidableEq α]

variable (h : preserved ψ C)

theorem preserved_image (B : Submodule K C) :
    preserved (subOp C h) B ↔ preserved ψ (B.map C.subtype) := by
  constructor
  · rintro hb _ ⟨x,hx,rfl⟩
    exact ⟨_,hb x hx,rfl⟩
  · intro hb x hx
    obtain ⟨y,hy,he⟩ := hb _ ⟨x,hx,rfl⟩
    exact (show y = subOp C h x from Subtype.ext he) ▸ hy

include hv hi hp hs in
theorem newton_image [FiniteDimensional K V] (B : Submodule K C)
    (hb : preserved (subOp C h) B) :
    newton v (subOp C h) B hb = newton v ψ (B.map C.subtype)
      ((preserved_image C h B).mp hb) := by
  let e := B.equivMapOfInjective C.subtype (Submodule.subtype_injective C)
  let τ := subOp (B.map C.subtype) ((preserved_image C h B).mp hb)
  have hadd (x y) : τ (x+y) = τ x + τ y := Subtype.ext (hp _ _)
  have hscalar (a : K) (x) : τ (a • x) = σ a • τ x := Subtype.ext (hs _ _)
  let b := finBasis K B
  let c := finBasis K (B.map C.subtype)
  refine Eq.trans ?_ (volume hv hi hadd hscalar (b.map e) c)
  rw [Basis.det_map]
  change v (b.det (subOp B hb ∘ b)) = _
  congr 2
  funext x
  exact (e.eq_symm_apply.mpr rfl)

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.WeakAdmissibilityComputedOnTheWholeOfAStableSubobject
section



/-! # Intrinsic and ambient weak admissibility -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (hp : ∀ x y, ψ (x+y) = ψ x + ψ y) (hs : ∀ a x, ψ (a • x) = σ a • ψ x)
    {α : Type w} [Fintype α] [DecidableEq α]

include hv hi hp hs in
theorem numerical_image [FiniteDimensional K V] (h : preserved ψ C) (hf : Antitone f) :
    numerical v (subOp C h) (steps C f) ⊤ ↔ numerical v ψ f C := by
  have ht : (⊤ : Submodule K C).map C.subtype = C := by
    rw [Submodule.map_top,C.range_subtype]
  have h₀ : preserved (subOp C h) (⊤ : Submodule K C) := fun _ _ ↦ Submodule.mem_top
  have he : hodge (steps C f) ⊤ = newton v (subOp C h) ⊤ h₀ ↔
      hodge f C = newton v ψ C h := by
    rw [hodge_image C hf,newton_image C hv hi hp hs h]
    have aux (A : Submodule K V) (eq : A = C) (ha : preserved ψ A) :
        (hodge f A = newton v ψ A ha) ↔ hodge f C = newton v ψ C h := by
      subst A
      rfl
    exact aux _ ht _
  constructor
  · rintro ⟨_,hh,hsub⟩
    refine ⟨h,he.mp hh,?_⟩
    intro A hAC
    have ha : (A.comap C.subtype).map C.subtype = A := by
      rw [Submodule.map_comap_eq,C.range_subtype,inf_eq_right.mpr hAC]
    rw [← ha]
    intro hb
    have hx := hsub _ le_top ((preserved_image C h _).mpr hb)
    rwa [hodge_image C hf,newton_image C hv hi hp hs h] at hx
  · rintro ⟨_,hh,hsub⟩
    refine ⟨h₀,he.mpr hh,?_⟩
    intro A _ ha
    rw [hodge_image C hf,newton_image C hv hi hp hs h]
    exact hsub _ (le_trans (Submodule.map_mono le_top) ht.le) _

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RecoveringTheIntrinsicTrivializationOfTheSubobject
section


/-! # The filtered trivialization on the image gives one on the subobject itself -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

variable {X : Type u} [AddCommGroup X] [Module R X]
    {u : X →ₗ[R] (R ⊗[K] V)} (hu : LinearMap.range u = C.baseChange R)

theorem pull_injective (h : Function.Injective u) : Function.Injective (pull C u hu) := by
  intro x y e
  exact h (by rw [← pull_value C u hu,← pull_value C u hu y,e])

theorem pull_full : LinearMap.range (pull C u hu) = (⊤ : Submodule K C).baseChange R := by
  rw [Submodule.baseChange_top,LinearMap.range_eq_top]
  intro x
  have hx : C.subtype.baseChange R x ∈ LinearMap.range u := by
    rw [hu]
    exact (Integral.inclusionIso R C x).property
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,Integral.inject R C (by rw [pull_value C u hu,hy])⟩

theorem from_image [FiniteDimensional K V] (hf : Antitone f)
    (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    (H : split φ j i Λ T (periodStep l Λ f) C) :
    split φ j i Λ (onPeriods C h hT he) (periodStep l Λ (steps C f)) ⊤ := by
  obtain ⟨Y,_,_,_,u,w,B⟩ := H
  refine ⟨Y,inferInstance,inferInstance,inferInstance,pull C u B.image,pull C w B.imageD,
    ⟨pull_injective C B.image B.inject,pull_injective C B.imageD B.injectD,
    pull_full C B.image,pull_full C B.imageD,?_,?_,?_⟩⟩
  · intro x
    apply Integral.inject D C
    rw [← push_base,pull_value,pull_value,B.extend]
  · intro x
    apply Integral.inject R C
    rw [onPeriods_val,pull_value,pull_value,B.frobenius]
  · intro a x
    rw [← strict C l Λ hf lo hi,pull_value,B.filtered]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSubobjectTestFromWeakAdmissibilityOfWholeModules
section





/-! # Deriving the subobject test from the theorem for whole modules -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

def whole (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      (numerical v ψ f ⊤ ↔
        split φ (overGround i k) i Λ T (periodStep l Λ f) ⊤)


open Induced

theorem criterion_of_whole [Nontrivial R] {φ : R →ₐ[k] R}
    {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (H : whole φ i l Λ σ v) : criterion φ i l Λ σ v := by
  letI := scalarRing i k
  intro V _ _ _ ψ f hj hp hs hf lo up T hT he C
  have lemmaC (h : preserved ψ C) : numerical v ψ f C ↔
      split φ (overGround i k) i Λ T (periodStep l Λ f) C := by
    obtain ⟨ha,hb,hc⟩ := bounds C hf lo up
    rw [← numerical_image C hv hi hp hs h hf]
    refine (H C (subOp C h) (steps C f) ?_ ?_ ?_ ha hb hc (onPeriods C h hT he)
      (onPeriods_add C h hT he) (onPeriods_pure C h hT he)).trans
      ⟨to_image C h hT he hf lo up,from_image C h hT he hf lo up⟩
    · exact fun _ _ hxy ↦ Subtype.ext (hj (congrArg Subtype.val hxy))
    · exact fun x y ↦ Subtype.ext (hp x y)
    · exact fun a x ↦ Subtype.ext (hs a x)
  exact ⟨fun e ↦ (lemmaC (Classical.choose e)).mp e,
    fun e ↦ (lemmaC (Induced.invariant C he e)).mpr e⟩

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheRationalStructureOfTheCrystallineSolutionSpace
section


/-! # Rational scalars on the period space and the canonical comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 42500
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

abbrev restricted (k : Type v) (R K V : Type u) [Field k] [CommRing R] [Field K]
    [AddCommGroup V] [Module K V] [Algebra k R] [Algebra K R] : Module k (R ⊗[K] V) :=
  Module.compHom (R ⊗[K] V) (algebraMap k R)

attribute [local instance] restricted

theorem scalar (a : k) (x : R ⊗[K] V) : a • x = algebraMap k R a • x := rfl

theorem tower (k : Type v) (R K V : Type u) [Field k] [CommRing R] [Field K]
    [AddCommGroup V] [Module K V] [Algebra k R] [Algebra K R] :
    IsScalarTower k R (R ⊗[K] V) :=
  ⟨fun a b x ↦ by rw [Algebra.smul_def,mul_smul]; rfl⟩

attribute [local instance] tower

def beta (S : Submodule k (R ⊗[K] V)) := LinearMap.liftBaseChange R S.subtype

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheRationalColumnsOfTheWholeCrystallineComparison
section


/-! # The map on rational columns -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 64000

def column (u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)) : Y →ₗ[k] (R ⊗[K] V) :=
  { toFun y := u ((1:R) ⊗ₜ[k] y)
    map_add' x y := (congrArg u (tmul_add (R:=k) (1:R) x y)).trans (map_add u _ _)
    map_smul' c y := (congrArg u (tmul_smul (R:=k) c (1:R) y)).trans
      (u.map_smul_of_tower c ((1:R) ⊗ₜ[k] y)) }

theorem column_injective [Nontrivial R] (hu : Function.Injective u) :
    Function.Injective (column u) := by
  intro x y h
  have h₀ : (1:R) ⊗ₜ[k] x = (1:R) ⊗ₜ[k] y := hu h
  apply sub_eq_zero.mp
  have h₁ : (1:R) ⊗ₜ[k] (x-y) = 0 := by rw [tmul_sub,h₀,sub_self]
  rwa [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at h₁

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheNaturalMapFromSolutionsToDeRhamPeriods
section


/-! # The map to the de Rham period field and the extended comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem push_smul (i : R →ₐ[K] D) (a : R) (x : R ⊗[K] V) :
    push i (a • x) = i a • push i x := by
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul c y =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,map_tmul,AlgHom.toLinearMap_apply,
      map_mul,map_tmul,AlgHom.toLinearMap_apply,TensorProduct.smul_tmul',smul_eq_mul]

def toFiltered (i : R →ₐ[K] D) (j : R →ₐ[k] D) (h : ∀ z, j z = i z) :
    (R ⊗[K] V) →ₗ[k] (D ⊗[K] V) :=
  { toFun := push i
    map_add' _ _ := map_add _ _ _
    map_smul' c y := by
      change push i (algebraMap k R c • y) = algebraMap k D c • push i y
      rw [push_smul,← h,j.commutes] }

def betaD (i : R →ₐ[K] D) (j : R →ₐ[k] D) (h : ∀ z, j z = i z)
    (S : Submodule k (R ⊗[K] V)) :=
  LinearMap.liftBaseChange D ((toFiltered i j h).comp S.subtype)

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.CrystallineAdmissibilityByTheNaturalPeriodMaps
section


/-! # The solution space and admissibility in terms of the natural maps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

def realizes (T : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D)
    (P : ℤ → Set (D ⊗[K] V)) (S : Submodule k (R ⊗[K] V)) : Prop :=
  ∀ x, x ∈ S ↔ T x = x ∧ push i x ∈ P 0

def admissible (T : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D)
    (j : R →ₐ[k] D) (h : ∀ z, j z = i z) (Λ : ℤ → Set D) (P : ℤ → Set (D ⊗[K] V)) : Prop :=
  ∃ S : Submodule k (R ⊗[K] V), realizes T i P S ∧ FiniteDimensional k S ∧
    Function.Bijective (beta S) ∧ Function.Bijective (betaD i j h S) ∧
    ∀ a x, betaD i j h S x ∈ P a ↔ step Λ a x

omit [Algebra k D] in
theorem unique {S S' : Submodule k (R ⊗[K] V)}
    (hs : realizes T i P S) (hs' : realizes T i P S') : S = S' := by
  ext x
  exact (hs x).trans (hs' x).symm

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSolutionSpaceIsTheImageOfTheRationalColumns
section


/-! # Identifying all solutions and transporting the scalar filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem columns [FiniteDimensional k Y] (hf : fundamental φ j Λ)
    (B : BasisOn φ j i Λ T P ⊤ u w) :
    realizes T i P (LinearMap.range (column u)) := by
  have full : Function.Surjective u := LinearMap.range_eq_top.mp
    (B.image.trans (Submodule.baseChange_top R))
  intro x
  obtain ⟨y,rfl⟩ := full x
  rw [B.frobenius,B.inject.eq_iff,B.extend,B.filtered,fixed_step hf]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,B.inject hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩

theorem step_equiv (g : Y ≃ₗ[k] W) (Λ : ℤ → Set D) (a : ℤ) (x : D ⊗[k] Y) :
    step Λ a (g.toLinearMap.baseChange D x) ↔ step Λ a x := by
  constructor
  · intro h f
    have ht := h (f.comp g.symm.toLinearMap)
    have hfg : (f.comp g.symm.toLinearMap).comp g.toLinearMap = f := by
      ext y
      simp
    rw [component_map,hfg] at ht
    exact ht
  · intro h f
    rw [component_map]
    exact h _

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.BothCanonicalMapsCoincideWithTheGivenTrivialization
section


/-! # The two canonical maps in rational coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem crystalline_map (hc : Function.Injective (column u)) (x : R ⊗[k] Y) :
    beta (LinearMap.range (column u))
      ((LinearEquiv.ofInjective (column u) hc).toLinearMap.baseChange R x) = u x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul,beta,LinearMap.liftBaseChange_tmul]
    change a • u ((1:R) ⊗ₜ[k] y) = _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem deRham_map (h : ∀ z, j z = i z) (B : BasisOn φ j i Λ T P ⊤ u w)
    (hc : Function.Injective (column u)) (x : D ⊗[k] Y) :
    betaD i j h (LinearMap.range (column u))
      ((LinearEquiv.ofInjective (column u) hc).toLinearMap.baseChange D x) = w x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul,betaD,LinearMap.liftBaseChange_tmul]
    change a • push i (u ((1:R) ⊗ₜ[k] y)) = _
    rw [B.extend,push,map_tmul,AlgHom.toLinearMap_apply,map_one j,LinearMap.id_apply,
      ← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.CrystallineAdmissibilityOfAFilteredTrivialization
section


/-! # Recovering the canonical admissibility maps from a trivialization -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem bijection {X Z H : Type u} (e : X → Z) (f : Z → H) (g : X → H)
    (he : Function.Surjective e) (hg : Function.Bijective g) (h : ∀ x, f (e x) = g x) :
    Function.Bijective f := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := he x
    obtain ⟨b,rfl⟩ := he y
    rw [h,h]
    exact fun ha ↦ congrArg e (hg.1 ha)
  · intro y
    obtain ⟨a,rfl⟩ := hg.2 y
    exact ⟨_,h a⟩

theorem of_basis [Nontrivial R] [FiniteDimensional k Y] (h : ∀ z, j z = i z)
    (hf : fundamental φ j Λ) (B : BasisOn φ j i Λ T P ⊤ u w) :
    admissible T i j h Λ P := by
  have hc := column_injective B.inject
  let e := LinearEquiv.ofInjective (column u) hc
  have hr : Function.Surjective (e.toLinearMap.baseChange R) :=
    (LinearEquiv.baseChange k R _ _ e).surjective
  have hd : Function.Surjective (e.toLinearMap.baseChange D) :=
    (LinearEquiv.baseChange k D _ _ e).surjective
  have hu : Function.Surjective u := LinearMap.range_eq_top.mp
    (B.image.trans (Submodule.baseChange_top R))
  have hw : Function.Surjective w := LinearMap.range_eq_top.mp
    (B.imageD.trans (Submodule.baseChange_top D))
  refine ⟨LinearMap.range (column u),columns hf B,inferInstance,
    bijection _ _ _ hr ⟨B.inject,hu⟩ (crystalline_map hc),
    bijection _ _ _ hd ⟨B.injectD,hw⟩ (deRham_map h B hc),?_⟩
  intro a x
  obtain ⟨y,rfl⟩ := hd x
  rw [step_equiv,deRham_map h B hc,B.filtered]

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.CompatibilityOfTheCanonicalMapsWithFrobeniusAndTheInclusion
section


/-! # Frobenius equivariance and compatibility of the comparison maps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem extend (h : ∀ z, j z = i z) (S : Submodule k (R ⊗[K] V)) (x : R ⊗[k] S) :
    push i (beta S x) = betaD i j h S (push (W:=↥S) j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,push]
  | add a b ha hb =>
    unfold push at *
    rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a y =>
    rw [beta,LinearMap.liftBaseChange_tmul,push_smul]
    unfold push betaD
    rw [map_tmul,AlgHom.toLinearMap_apply,h,LinearMap.id_apply,LinearMap.liftBaseChange_tmul]
    rfl

omit [Algebra k D] in
theorem commutes {S : Submodule k (R ⊗[K] V)} (hs : realizes T i P S)
    (ha : ∀ x y, T (x+y) = T x + T y) (hf : ∀ (a : R) x, T (a • x) = φ a • T x)
    (x : R ⊗[k] S) :
    T (beta S x) = beta S (push (W:=↥S) φ x) := by
  have h₀ : T 0 = 0 := by simpa using ha 0 0
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,h₀]
  | add a b hy hz => rw [map_add,ha,hy,hz,map_add,map_add]
  | tmul a y =>
    rw [beta,LinearMap.liftBaseChange_tmul,hf,Submodule.subtype_apply,((hs _).mp y.property).1,
      map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,LinearMap.liftBaseChange_tmul]
    rfl

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheWholeSpaceTrivializationIsEquivalentToCanonicalAdmissibility
section



/-! # Equivalence with the existence of a filtered Frobenius trivialization -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}

namespace Canonical
variable {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

attribute [local instance] restricted tower

theorem split_iff [Nontrivial R] (h : ∀ z, j z = i z) (hb : fundamental φ j Λ)
    (ha : ∀ x y, T (x+y) = T x + T y) (hf : ∀ (a : R) x, T (a • x) = φ a • T x) :
    split φ j i Λ T P ⊤ ↔ admissible T i j h Λ P := by
  constructor
  · rintro ⟨Y,_,_,_,u,w,B⟩
    exact of_basis h hb B
  · rintro ⟨S,hs,hfS,hc,hd,hfil⟩
    exact ⟨S,inferInstance,inferInstance,hfS,beta S,betaD i j h S,
      hc.1,hd.1,(LinearMap.range_eq_top.mpr hc.2).trans (Submodule.baseChange_top R).symm,
      (LinearMap.range_eq_top.mpr hd.2).trans (Submodule.baseChange_top D).symm,
      extend h S,commutes hs ha hf,hfil⟩

end Canonical

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TranslatingTheTwoTensorFiltrationsInATateTwist
section


/-! # Translation of the two tensor filtrations in a twist -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]

theorem shift (f : ℤ → Submodule L (L ⊗[K] V)) (r a : ℤ) :
    periodStep l Λ (fun j ↦ f (j-r)) a = periodStep l Λ f (a-r) := by
  unfold periodStep
  apply congrArg (fun C : Submodule K (D ⊗[K] V) ↦ (C : Set (D ⊗[K] V)))
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro ⟨n,b,h,hb⟩
    exact ⟨n-r,b,by rwa [show a-r-(n-r) = a-n by omega],hb⟩
  · rintro ⟨n,b,h,hb⟩
    exact ⟨n+r,b,by rwa [show a-(n+r) = a-r-n by omega],by simpa only [add_sub_cancel_right] using hb⟩

theorem step_shift [Algebra k D] (r : ℤ) (z : D)
    (h : ∀ a x, z*x ∈ Λ a ↔ x ∈ Λ (a-r)) (a : ℤ) (x : D ⊗[k] W) :
    step Λ a (z • x) ↔ step Λ (a-r) x := by
  unfold step
  exact forall_congr' fun f ↦ by rw [map_smul,smul_eq_mul,h]

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.IntegralPowersOfTheTatePeriodIncludingNegativeTwists
section


/-! # Integral powers of a Tate period -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

namespace Twisting
variable {Λ : ℤ → Set D} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {W : Type u} [AddCommGroup W] [Module k W]

theorem power_shift (z : D) (hz : z ≠ 0)
    (h : ∀ a x, z*x ∈ Λ a ↔ x ∈ Λ (a-1)) (r a : ℤ) (x : D) :
    z ^ r * x ∈ Λ a ↔ x ∈ Λ (a-r) := by
  induction r using Int.induction_on generalizing a with
  | hz => rw [zpow_zero,one_mul,sub_zero]
  | hp n ih =>
    rw [zpow_add₀ hz,zpow_one,mul_comm _ z,mul_assoc,h,ih]
    rw [show a-1-(n:ℤ) = a-(n+1:ℤ) by omega]
  | hn n ih =>
    have he : z * (z ^ (-(n:ℤ)-1) * x) = z ^ (-(n:ℤ)) * x := by
      rw [← mul_assoc,mul_comm z,← zpow_add_one₀ hz,sub_add_cancel]
    rw [← show a+1-1 = a by omega,← h,he,ih]
    rw [show a+1- -(n:ℤ) = a+1-1- (-(n:ℤ)-1) by omega]

theorem mapped_powers {F : Type w} [FunLike F R R] [MonoidHomClass F R R]
    (op : F) (z : Rˣ) (c : kˣ)
    (h : op z.val = algebraMap k R c.val * z.val) (r : ℤ) :
    op (z ^ r).val = algebraMap k R (c.val ^ r) * (z ^ r).val := by
  have hu : Units.map (MonoidHomClass.toMonoidHom op) z =
      Units.map (algebraMap k R).toMonoidHom c * z := Units.ext h
  have he := congrArg (fun a : Rˣ ↦ a ^ r) hu
  dsimp only at he
  rw [← map_zpow,mul_zpow,← map_zpow] at he
  rw [← Units.val_zpow_eq_zpow_val]
  exact congrArg Units.val he

end Twisting

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
