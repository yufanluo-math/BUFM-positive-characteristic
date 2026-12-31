import CoreBatch10024
import CoreBatch10021


-- Positive.GeometricPointsOfThePullbackOfAnAffineCover
section


/-! # Geometric points of a pullback over any scalar tower -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
variable {B S V E : Type u} [CommRing B] [CommRing S] [CommRing V] [CommRing E]
    [Algebra B S] [Algebra B V] [Algebra S E] [Algebra B E] [IsScalarTower B S E]
    {G : Type u} [Group G] 

def pointEquiv : (V →ₐ[B] E) ≃ (S ⊗[B] V →ₐ[S] E) where
  toFun f := Algebra.TensorProduct.lift (Algebra.ofId S E) f (fun _ _ ↦ Commute.all _ _)
  invFun g := (g.restrictScalars B).comp Algebra.TensorProduct.includeRight
  left_inv f := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.lift (Algebra.ofId S E) f (fun _ _ ↦ Commute.all _ _) ((1:S) ⊗ₜ[B] x) = f x
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  right_inv g := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AlgHom.ext
      intro x
      let f := (g.restrictScalars B).comp Algebra.TensorProduct.includeRight
      change Algebra.TensorProduct.lift (Algebra.ofId S E) f (fun _ _ ↦ Commute.all _ _) ((1:S) ⊗ₜ[B] x) = f x
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]

theorem point_tmul (f : V →ₐ[B] E) (s : S) (v : V) :
    pointEquiv (S:=S) f (s ⊗ₜ[B] v) = algebraMap S E s * f v :=
  Algebra.TensorProduct.lift_tmul (Algebra.ofId S E) f (fun _ _ ↦ Commute.all _ _) _ _

theorem point_one (f : V →ₐ[B] E) (v : V) :
    pointEquiv (S:=S) f ((1:S) ⊗ₜ[B] v) = f v := by
  rw [point_tmul,map_one,one_mul]

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FunctorialityOfTheTwoActionsOnTheGeometricFibresOfThePullback
section


/-! # The deck maps and the action on the target field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
variable {B S V E : Type u} [CommRing B] [CommRing S] [CommRing V] [CommRing E]
    [Algebra B S] [Algebra B V] [Algebra S E] [Algebra B E] [IsScalarTower B S E]
    {G : Type u} [Group G] 

def restricted (S : Type u) [CommRing S] [Algebra B S] (g : V →ₐ[B] V) :
    S ⊗[B] V →ₐ[S] S ⊗[B] V :=
  Algebra.TensorProduct.map (AlgHom.id S S) g

theorem restricted_tmul (g : V →ₐ[B] V) (s : S) (v : V) :
    restricted S g (s ⊗ₜ[B] v) = s ⊗ₜ[B] (g v) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

theorem point_ext {f g : S ⊗[B] V →ₐ[S] E}
    (h : ∀ x, f ((1:S) ⊗ₜ[B] x) = g ((1:S) ⊗ₜ[B] x)) : f = g := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · exact AlgHom.ext h

theorem pre (f : V →ₐ[B] E) (g : V →ₐ[B] V) :
    pointEquiv (S:=S) (f.comp g) = (pointEquiv f).comp (restricted S g) := by
  apply point_ext
  intro v
  rw [point_one,AlgHom.comp_apply,AlgHom.comp_apply,restricted_tmul,point_one]

theorem post (f : V →ₐ[B] E) (g : E →ₐ[S] E) :
    g.comp (pointEquiv f) = pointEquiv ((g.restrictScalars B).comp f) := by
  apply point_ext
  intro v
  rw [AlgHom.comp_apply,point_one,point_one]
  rfl

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EveryPointOfARegularAffineCoverHasUniqueDeckCoordinates
section



/-! # Transitivity and freeness on a geometric fibre from the torsor isomorphism -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
variable {B S V E : Type u} [CommRing B] [CommRing S] [CommRing V] [CommRing E]
    [Algebra B S] [Algebra B V] [Algebra S E] [Algebra B E] [IsScalarTower B S E]
    {G : Type u} [Group G] 

/-- The affine torsor isomorphism, with its ordered deck maps. -/
structure Regular (r : G →* (V →ₐ[B] V)) where
  split : V ⊗[B] V ≃ₐ[V] (G → V)
  action : ∀ (g : G) (b : V), split ((1:V) ⊗ₜ[B] b) g = r g b

variable [Finite G] {r : G →* (V →ₐ[B] V)} [IsDomain E]

theorem Regular.bijective (t : Regular r) (α : V →ₐ[B] E) :
    Function.Bijective (fun g ↦ α.comp (r g)) := by
  letI := Fintype.ofFinite G
  have h (g : G) : leg t.split g = r g := AlgHom.ext (t.action g)
  constructor
  · intro g g' e
    exact distinguish t.split α (by rwa [h,h])
  · intro f
    obtain ⟨g,hg⟩ := lift_point t.split α f
    rw [h] at hg
    exact ⟨g,hg.symm⟩

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AChosenPointBeforeBaseChangeDeterminesTheEntireLabelledFibre
section


/-! # The action at a marked point determines the labels after base change -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
variable {B S V E : Type u} [CommRing B] [CommRing S] [CommRing V] [CommRing E]
    [Algebra B S] [Algebra B V] [Algebra S E] [Algebra B E] [IsScalarTower B S E]
    {G : Type u} [Group G] 

variable [Finite G] {r : G →* (V →ₐ[B] V)} [IsDomain E]

def deck (S : Type u) [CommRing S] [Algebra B S] (r : G →* (V →ₐ[B] V)) (g : G) :=
  restricted S (r g)

def coordinates (t : Regular r) (α : V →ₐ[B] E) : Chart (deck S r) E where
  label := (Equiv.ofBijective _ (t.bijective α)).trans pointEquiv
  right g h := by
    change pointEquiv (α.comp (r (g*h))) =
      (pointEquiv (α.comp (r g))).comp (restricted S (r h))
    rw [← pre,map_mul]
    rfl

theorem coordinates_one (t : Regular r) (α : V →ₐ[B] E) :
    (coordinates (S:=S) t α).label 1 = pointEquiv α := by
  change pointEquiv (S:=S) (α.comp (r 1)) = _
  rw [map_one]
  rfl

theorem motion (t : Regular r) (α : V →ₐ[B] E) (σ : E →ₐ[S] E)
    {g : G} (h : ∀ x, σ (α x) = α (r g x)) :
    σ.comp ((coordinates (S:=S) t α).label 1) = (coordinates (S:=S) t α).label g := by
  rw [coordinates_one,post]
  have eq : (σ.restrictScalars B).comp α = α.comp (r g) := AlgHom.ext h
  rw [eq]
  rfl

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.SimpleTransitivityFromTheOrbitOfOneGeometricPoint
section




/-! # Simple transitivity at one geometric point and at all its translates -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
def transitive (r : G →* (V →ₐ[B] V)) (α : V →ₐ[B] E) : Prop :=
  Function.Bijective fun g ↦ α.comp (r g)

theorem translate (α : V →ₐ[B] E) (r : G →* (V →ₐ[B] V)) (g h : G) :
    (α.comp (r g)).comp (r h) = α.comp (r (g*h)) := by
  rw [map_mul]
  rfl

theorem transitive.all (h : transitive r α) (x : V →ₐ[B] E) :
    transitive r x := by
  obtain ⟨g,rfl⟩ := h.2 x
  constructor
  · intro a b e
    simp only [translate] at e
    exact mul_left_cancel (h.1 e)
  · intro y
    obtain ⟨a,rfl⟩ := h.2 y
    exact ⟨g⁻¹*a,by simp only [translate,mul_inv_cancel_left]⟩

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EvaluatingTheCanonicalMapFromTheTensorSquareToTheGroup
section


/-! # The canonical map from the tensor square -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
def graph (r : G →* (V →ₐ[B] V)) (g : G) : V ⊗[B] V →ₐ[V] V :=
  Algebra.TensorProduct.lift (AlgHom.id V V) (r g) (fun _ _ ↦ Commute.all _ _)

def table (r : G →* (V →ₐ[B] V)) : V ⊗[B] V →ₐ[V] (G → V) where
  toFun t g := graph r g t
  map_one' := funext fun g ↦ map_one (graph r g)
  map_mul' x y := funext fun g ↦ map_mul (graph r g) x y
  map_zero' := funext fun g ↦ map_zero (graph r g)
  map_add' x y := funext fun g ↦ map_add (graph r g) x y
  commutes' a := funext fun g ↦ (graph r g).commutes a

theorem graph_tmul (a b : V) (g : G) :
    graph r g (a ⊗ₜ[B] b) = a * r g b := rfl

theorem graph_pair (x : V →ₐ[B] E) (g : G) (t : V ⊗[B] V) :
    x (graph r g t) = atPair x (x.comp (r g)) t := by
  have h : x.comp ((graph r g).restrictScalars B) = atPair x (x.comp (r g)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    exact map_mul x a (r g b)
  exact DFunLike.congr_fun h t

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.PairsOfPointsDetectTheIntegralTensorSquare
section


/-! # Geometric detection of equations on the integral tensor square -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
variable [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E]
theorem detect_pair {a b : V ⊗[B] V} (h : ∀ x y : V →ₐ[B] E,
    atPair x y a = atPair x y b) : a = b := by
  letI : Algebra.Etale B (V ⊗[B] V) := Algebra.Etale.comp B V _
  letI : Module.Flat B (V ⊗[B] V) := Module.Flat.trans B V _
  apply detect (R:=B) (Ω:=E)
  intro f
  let x := f.comp (Algebra.TensorProduct.includeLeft (S:=B))
  let y := f.comp Algebra.TensorProduct.includeRight
  have hf : f = atPair x y := by
    apply Algebra.TensorProduct.ext'
    intro u v
    change f _ = f (u ⊗ₜ[B] (1:V)) * f ((1:V) ⊗ₜ[B] v)
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [hf]
  exact h x y

theorem transitive.injective (h : transitive r α) : Function.Injective (table r) := by
  intro a b e
  apply detect_pair (E:=E)
  intro x y
  obtain ⟨g,hg⟩ := (h.all x).2 y
  change x.comp (r g) = y at hg
  rw [← hg,← graph_pair,← graph_pair]
  exact congrArg x (congrFun e g)

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TranslatesOfTheDiagonalLiftTheCoordinateFunctions
section


/-! # Using the diagonal of the finite étale algebra for the coordinate functions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
variable [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E]
def shift (r : G →* (V →ₐ[B] V)) (g : G) : V ⊗[B] V →ₐ[B] V ⊗[B] V :=
  Algebra.TensorProduct.map (r g) (AlgHom.id B V)

omit [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E] in
theorem pair_shift (x y : V →ₐ[B] E) (g : G) (d : V ⊗[B] V) :
    atPair x y (shift r g d) = atPair (x.comp (r g)) y d := by
  have e : (atPair x y).comp (shift r g) = atPair (x.comp (r g)) y := by
    apply Algebra.TensorProduct.ext'
    intro _ _
    rfl
  exact DFunLike.congr_fun e d

theorem transitive.delta (h : transitive r α) :
    ∃ t : G → V ⊗[B] V, ∀ g i, graph r i (t g) = if g = i then 1 else 0 := by
  obtain ⟨d,hd⟩ := diagonal (R:=B) (A:=V) (Ω:=E)
  refine ⟨fun g ↦ shift r g d,?_⟩
  intro g i
  apply detect (R:=B) (Ω:=E)
  intro x
  have he : x.comp (r g) = x.comp (r i) ↔ g = i := (h.all x).1.eq_iff
  rw [graph_pair,pair_shift,hd,he,apply_ite x,map_one,map_zero]

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.SimpleTransitivityOnTheGenericFibreImpliesTheIntegralTorsorIsomorphism
section


/-! # The integral torsor isomorphism from the simply transitive generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
variable [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E]
variable [Finite G]

theorem transitive.surjective (h : transitive r α) : Function.Surjective (table r) := by
  letI := Fintype.ofFinite G
  obtain ⟨t,ht⟩ := h.delta
  intro f
  refine ⟨∑ g, algebraMap V (V ⊗[B] V) (f g) * t g,?_⟩
  funext i
  change graph r i _ = f i
  rw [map_sum]
  simp [graph_tmul,ht]

def transitive.regular (h : transitive r α) : Regular r where
  split := AlgEquiv.ofBijective (table r) ⟨h.injective,h.surjective⟩
  action g v := by
    change graph r g ((1:V) ⊗ₜ[B] v) = _
    rw [graph_tmul,one_mul]

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ContractionWithAWeightedSumOfGeometricPoints
section


/-! # Reconstructing a function from weighted traces -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Fintype G] (e : G ≃ (V →ₐ[B] E))
theorem weighted_contraction (f : G → E)
    (h : ∀ a : V, ∃ b : B, algebraMap B E b = ∑ i : G, e i a * f i)
    (d : V ⊗[B] V) : ∃ v : V, ∀ i : G, e i v = ∑ j : G, atPair (e i) (e j) d * f j := by
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | tmul a b =>
    obtain ⟨t,ht⟩ := h b
    refine ⟨a * algebraMap B V t,fun i ↦ ?_⟩
    simp only [map_mul,AlgHom.commutes,ht,Finset.mul_sum,atPair_tmul,mul_assoc]
  | add t u ht hu =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hu
    exact ⟨a+b,fun i ↦ by simp only [map_add,ha,hb,add_mul,Finset.sum_add_distrib]⟩

theorem interpolate [Algebra.Etale B V] (f : G → E)
    (h : ∀ a : V, ∃ b : B, algebraMap B E b = ∑ i : G, e i a * f i) :
    ∃ v : V, ∀ i : G, e i v = f i := by
  obtain ⟨d,hd⟩ := diagonal (R:=B) (A:=V) (Ω:=E)
  obtain ⟨v,hv⟩ := weighted_contraction e f h d
  exact ⟨v,fun i ↦ by simp [hv,hd,e.injective.eq_iff]⟩

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.DescentOfRightTranslationsByTheWeightedTracePairing
section


/-! # Right translations descend from labels when Galois acts by left translation -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
    [Fintype G] (e : G ≃ (V →ₐ[B] E))
omit [Fintype G] in
def leftAction : Prop :=
  ∀ σ : E ≃ₐ[B] E, ∃ g : G, ∀ i a, σ (e i a) = e (g*i) a

variable [Module.Finite B V] [IsIntegrallyClosed B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra L E]
    [IsScalarTower B L E] [IsGalois L E]
include L

theorem traces (h : leftAction e) (g : G) (x y : V) :
    ∃ b : B, algebraMap B E b = ∑ i : G, e i x * e (i*g) y := by
  apply fixed_integral L
  · exact IsIntegral.sum _ fun i _ ↦
      ((Algebra.IsIntegral.isIntegral (R:=B) x).map (e i)).mul
        ((Algebra.IsIntegral.isIntegral (R:=B) y).map (e (i*g)))
  intro σ
  obtain ⟨a,ha⟩ := h σ
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro i
  rw [map_mul,ha,ha,← mul_assoc]
  rfl

theorem translate_exists [Algebra.Etale B V] (h : leftAction e) (g : G) (x : V) :
    ∃ y : V, ∀ i : G, e i y = e (i*g) x :=
  interpolate e _ (fun b ↦ traces e L h g b x)

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheRightTranslationLawsFollowFromTheirValuesOnTheGenericFibre
section


/-! # The descended operators are algebra maps and form a right action on points -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
variable [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E]
    (e : G ≃ (V →ₐ[B] E))
omit [Group G] in
theorem equal_on_labels {x y : V} (h : ∀ i, e i x = e i y) : x = y := by
  apply detect (R:=B) (Ω:=E)
  intro a
  obtain ⟨i,rfl⟩ := e.surjective a
  exact h i

theorem right_action
    (h : ∀ (g : G) (x : V), ∃ y : V, ∀ i : G, e i y = e (i*g) x) :
    ∃ r : G →* (V →ₐ[B] V), ∀ i g x, e i (r g x) = e (i*g) x := by
  choose f hf using h
  let F (g : G) : V →ₐ[B] V :=
    { toFun := f g
      map_zero' := equal_on_labels e (fun i ↦ by rw [hf,map_zero,map_zero])
      map_one' := equal_on_labels e (fun i ↦ by rw [hf,map_one,map_one])
      map_add' := fun x y ↦ equal_on_labels e (fun i ↦ by rw [hf,map_add,map_add,hf,hf])
      map_mul' := fun x y ↦ equal_on_labels e (fun i ↦ by rw [hf,map_mul (e (i*g)),map_mul (e i),hf,hf])
      commutes' := fun a ↦ equal_on_labels e (fun i ↦ by rw [hf,AlgHom.commutes,AlgHom.commutes]) }
  refine ⟨⟨⟨F,?_⟩,?_⟩,fun i g x ↦ hf g x i⟩
  · exact AlgHom.ext fun x ↦ equal_on_labels e fun i ↦ (hf 1 x i).trans (by rw [mul_one];rfl)
  · intro g k
    apply AlgHom.ext
    intro x
    apply equal_on_labels e
    intro i
    change e i (f (g*k) x) = e i (f g (f k x))
    rw [hf,hf,hf,mul_assoc]

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RecoveringTheEntireIntegralTorsorFromTheGenericLabelling
section


/-! # A generically regular finite étale algebra over a normal base is a torsor -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Pullback
open LinePaths.GeometricLine.Orbits
namespace Geometric
variable {B V E G : Type u} [CommRing B] [CommRing V] [Algebra B V] [Field E] [Algebra B E]
    [Group G] {r : G →* (V →ₐ[B] V)} {α : V →ₐ[B] E}
variable [Algebra.Etale B V] [Module.Flat B V] [FaithfulSMul B E] [IsAlgClosed E]
    (e : G ≃ (V →ₐ[B] E))
theorem descent [Module.Finite B V] [IsIntegrallyClosed B] [Finite G]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra L E]
    [IsScalarTower B L E] [IsGalois L E] (h : leftAction e) :
    ∃ (r : G →* (V →ₐ[B] V)) (_ : Regular r), ∀ i g, (e i).comp (r g) = e (i*g) := by
  letI := Fintype.ofFinite G
  obtain ⟨r,hr⟩ := right_action e (translate_exists e L h)
  have ht : transitive r (e 1) := by
    have he : (fun i ↦ (e 1).comp (r i)) = e := by
      funext i
      exact AlgHom.ext fun x ↦ (hr 1 i x).trans (by rw [one_mul])
    rw [transitive,he]
    exact e.bijective
  exact ⟨r,ht.regular,fun i g ↦ AlgHom.ext (hr i g)⟩

end Geometric

end Pullback
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
