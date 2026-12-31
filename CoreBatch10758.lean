import Packed743.B0036
import CoreBatch10465


-- ComparisonIdentities
section


/-! # Elementary identities forced by a comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type v} [Field k] {E D R K V : Type u} [Field E] [Field D] [Algebra E D]
    [Algebra k E] [Algebra k D] [IsScalarTower k E D]
    {ι J : Type u} [Fintype J] [DecidableEq J] (b : Basis J E D)
variable [CommRing R] [Algebra k R] [Field K] [Algebra K R]
    [AddCommGroup V] [Module K V]
variable (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))

structure Pointed (a : E → V → V) : Prop where
  vanish : ∀ x, a 0 x = 0
  identity : ∀ x, a 1 x = x
  zero : ∀ r, a r 0 = 0

variable [Nontrivial R]

theorem zero_preserved (σ : R →ₐ[k] R) (m : End k (ι → E)) (T : V → V)
    (h : ∀ x, operate σ m (value e x) = value e (T x)) : T 0 = 0 := by
  apply CompareActions.injective e
  rw [← h]
  simp [value]

theorem pointed (a : E → V → V)
    (h : ∀ c x, operate (AlgHom.id k R) (scalarOp k ι c) (value e x) = value e (a c x)) :
    Pointed a := by
  refine ⟨?_,?_,fun r ↦ zero_preserved e _ _ _ (h r)⟩
  · intro x
    apply CompareActions.injective e
    rw [← h]
    have hp (w : R ⊗[k] (ι → E)) :
        operate (AlgHom.id k R) (scalarOp k ι (0:E)) w = 0 := by
      induction w using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul s y =>
        rw [operate_tmul]
        change _ ⊗ₜ[k] ((0:E) • y) = _
        simp
      | add x y hx hy => rw [map_add,hx,hy,add_zero]
    rw [hp,value,tmul_zero,map_zero]
  · intro x
    apply CompareActions.injective e
    have hid : scalarOp k ι (1:E) = LinearMap.id := by
      apply LinearMap.ext
      exact fun y ↦ one_smul E y
    rw [← h,hid,CoordinateComparison.id_op]

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end


-- ComparisonColumns
section



/-! # Moving one rational column to another by a coefficient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {E D K V F J : Type u} [Field E] [Field D] [Algebra E D]
    [Field K] [AddCommGroup V] [Module K V] [Field F]
    [Algebra K F] [Algebra E F] [Algebra D F] [IsScalarTower E D F]
    [Fintype J] [DecidableEq J] (b : Basis J E D)

variable {a : E → V → V} (h : Pointed a)
include h

theorem one_column (c : D) (j : J) (x : V) (i : J) :
    action b a c (Pi.single j x) i = a (coeff b c i j) x := by
  rw [action,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro d _ hd
    rw [Pi.single_eq_of_ne hd,h.zero]
  · simp

theorem old_scalar (r : E) (j : J) (x : V) :
    action b a (algebraMap E D r) (Pi.single j x) = Pi.single j (a r x) := by
  funext i
  rw [one_column b h,coeff,← Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul,
    b.repr_self_apply]
  by_cases e : i = j
  · subst i
    simp
  · rw [if_neg (Ne.symm e),mul_zero,h.vanish,Pi.single_eq_of_ne e]

theorem move_column (i j : J) (x : V) :
    action b a (b i / b j) (Pi.single j x) = Pi.single i x := by
  funext d
  rw [one_column b h,coeff,div_mul_cancel₀ _ (b.ne_zero j),b.repr_self_apply]
  by_cases e : d = i
  · subst d
    simp [h.identity]
  · rw [if_neg (Ne.symm e),h.vanish,Pi.single_eq_of_ne e]

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end


-- CoefficientComponent
section


/-! # The distinguished coefficient component under enlargement -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {E D K V F J : Type u} [Field E] [Field D] [Algebra E D]
    [Field K] [AddCommGroup V] [Module K V] [Field F]
    [Algebra K F] [Algebra E F] [Algebra D F] [IsScalarTower E D F]
    [Fintype J] [DecidableEq J] (b : Basis J E D)

open Component
variable {a : E → V → V} (h : Pointed a) (j : J)


variable (K F) in
def mapColumn : Space (K:=K) F a →ₗ[F] Space (K:=K) F (action b a) :=
  Component.desc a ((Component.read (K:=K) F (action b a)).comp
    (LinearMap.single K (fun _ : J ↦ V) j)) (fun r x ↦ by
      simp only [LinearMap.comp_apply,LinearMap.single_apply]
      rw [← old_scalar b h,Component.read_act,IsScalarTower.algebraMap_apply E D F r])

theorem mapColumn_read (x : V) :
    mapColumn (K:=K) (F:=F) b h j (Component.read F a x) =
      Component.read F (action b a) (Pi.single j x) :=
  Component.desc_read _ _ _ _

theorem in_image (x : J → V) : ∃ y,
    mapColumn (K:=K) (F:=F) b h j y = Component.read F (action b a) x := by
  refine ⟨∑ i, algebraMap D F (b i / b j) • Component.read F a (x i),?_⟩
  rw [map_sum]
  simp_rw [map_smul,mapColumn_read,← Component.read_act,move_column b h]
  rw [← map_sum,Finset.univ_sum_single]

theorem onto_column : Function.Surjective (mapColumn (K:=K) (F:=F) b h j) := by
  intro z
  induction z using Component.induction F (action b a) with
  | hz => exact ⟨0,map_zero _⟩
  | ha x y hx hy =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨s+t,map_add _ s t⟩
  | hs r x =>
    obtain ⟨y,hy⟩ := in_image (K:=K) (F:=F) b h j x
    exact ⟨r • y,by rw [map_smul,hy]⟩

variable (K F) in
def identify [FiniteDimensional K V]
    (eq : finrank F (Space (K:=K) F a) = finrank F (Space (K:=K) F (action b a))) :
    Space (K:=K) F a ≃ₗ[F] Space (K:=K) F (action b a) :=
  LinearEquiv.ofBijective (mapColumn (K:=K) (F:=F) b h j)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr
      (onto_column b h j),onto_column b h j⟩

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end
