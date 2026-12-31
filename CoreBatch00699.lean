import CoreBatch00682
import CoreBatch00683
import CoreBatch00676
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import CoreBatch00563
import CoreBatch00619
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import CoreBatch00480
import CoreBatch00525


-- NaturalAccess
section



/-! # Equivariance and injectivity of the reference fibre in the full pencil -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
open BUFM.Transport.Hypersurface
variable [NeZero m] (hc : Fintype.card J = m)
variable (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1)

variable [T1Space B] {d : B}

theorem along_natural (h₀ : t b = 0) (ht : Continuous t) (e : Edge m (t b) (t d))
    (x : Fibre m J) :
    act t c s h (fibreAlong hc ht e (centralFibre h₀ x)).val =
      (fibreAlong hc ht e (centralFibre h₀ (auto c s x))).val := by
  change act t c s h (send hc d (centralFibre h₀ x).val) =
      send hc d (centralFibre h₀ (auto c s x)).val
  have w : Edge m (t (parameter t m J (centralFibre h₀ x).val)) (t d) := by
    rw [show parameter t m J (centralFibre h₀ x).val = b from (centralFibre h₀ x).prop]
    exact e
  rw [act_send hc c s h _ w,centre_natural]

namespace Stars
variable {S A : Set ℂ} {x y : S}
    (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : y.val ∈ A)

theorem natural (v : Fibre m J) :
    act id c s h (Collar.inFamily S m J
      (locate (atRadius hc hr ha h₀ hs hy (centralFibre h₀))) v) =
    Collar.inFamily S m J (locate (atRadius hc hr ha h₀ hs hy (centralFibre h₀))) (auto c s v) := by
  change act id c s h (extend S m J (fibreAlong hc continuous_subtype_val
      (spoke_edge hr ha h₀ hs hy) (centralFibre h₀ v)).val) =
    extend S m J (fibreAlong hc continuous_subtype_val
      (spoke_edge hr ha h₀ hs hy) (centralFibre h₀ (auto c s v))).val
  rw [act_extend,along_natural hc c s h h₀]

theorem reference_injective {X : Type w} [TopologicalSpace X]
    (r : X ≃ₜ Over (parameter (Subtype.val : S → ℂ) m J) y) :
    Function.Injective (Collar.inFamily S m J (locate r)) :=
  fun _ _ e ↦ r.injective (Subtype.ext (extend_injective e))

end Stars

end Pencil
end BUFM.Singular
end

end


-- FullFibre
section


/-! # Identifying open and full fibres without any choice of projective coordinates -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}

variable {S : Set ℂ} {a : S}

theorem extend_over (x : subfamily S m J) :
    parameter id m J (extend S m J x) = (parameter Subtype.val m J x).val :=
  Quotient.inductionOn x (fun _ ↦ rfl)

theorem extend_shrink (z : Region S m J) :
    extend S m J (shrink z) = z.val := by
  have u : point z.val.out = z.val := Quotient.out_eq _
  exact u

def fullFibre (h : IsOpen S) (a : S) :
    Over (parameter (Subtype.val : S → ℂ) m J) a ≃ₜ Over (parameter id m J) a.val where
  toFun x := ⟨extend S m J x.val,(extend_over x.val).trans
    (congrArg Subtype.val (show parameter Subtype.val m J x.val = a from x.prop))⟩
  invFun y :=
    let z : Region S m J := ⟨y.val,by
      show parameter id m J y.val ∈ S
      rw [show parameter id m J y.val = a.val from y.prop]
      exact a.prop⟩
    ⟨shrink z,show parameter Subtype.val m J (shrink z) = a from Subtype.ext
      ((parameter_shrink z).trans y.prop)⟩
  left_inv x := Subtype.ext (shrink_extend x.val _)
  right_inv y := Subtype.ext (extend_shrink _)
  continuous_toFun := (continuous_extend.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (shrink_continuous h).comp
    exact continuous_subtype_val.subtype_mk _

def wholeReference [NeZero m] (hc : Fintype.card J = m) {A : Set ℂ}
    (ho : IsOpen S) (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    {x : S} (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : a.val ∈ A) :
    Fibre m J ≃ₜ Over (parameter id m J) a.val :=
  (Stars.atRadius hc hr ha h₀ hs hy (centralFibre h₀)).trans (fullFibre ho a)

theorem whole_natural [NeZero m] (hc : Fintype.card J = m) {A : Set ℂ}
    (ho : IsOpen S) (hr : ∀ z ∈ S, z ^ m ≠ (1:ℂ)) (ha : A ⊆ S)
    {x : S} (h₀ : x.val = 0) (hs : StarConvex ℝ 0 A) (hy : a.val ∈ A)
    (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1) (v : Fibre m J) :
    act id c s h (wholeReference hc ho hr ha h₀ hs hy v).val =
      (wholeReference hc ho hr ha h₀ hs hy (auto c s v)).val :=
  Stars.natural hc c s h hr ha h₀ hs hy v


end Pencil
end BUFM.Singular
end

end


-- LogarithmicPatch
section




/-! # A quadratic coordinate chart on the full Dwork total space -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
open Pair.Rotation
namespace Frame
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {o : J}
    (F : Frame m (Off o)) (hc : Fintype.card J = m)
    {k : ℕ} (e : Off o ≃ Fin k)
local notation "H" => EuclideanSpace ℝ (Fin k)

theorem outside_card (o : J) : Fintype.card (Off o) + 1 = Fintype.card J := by
  rw [←Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe o)

theorem ray_in (v : Off o → ℂ) : ray m v ∈ torus (Off o) :=
  fun _ ↦ Complex.exp_ne_zero _

def mapPoint (F : Frame m (Off o)) (e : Off o ≃ Fin k) (z : H × H) :=
  affine o m (ray m (F.recover e z))

theorem on_model {v : Off o → ℂ} (h : v ∈ F.core) :
    F.mapPoint e (F.model e v) = affine o m (ray m v) := by
  rw [mapPoint,F.recover_model e h]

theorem inject : InjOn (F.mapPoint e) (F.domain e) := by
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩ := F.presented e hx
  obtain ⟨v,hv,rfl⟩ := F.presented e hy
  rw [F.on_model e hu,F.on_model e hv] at h
  have hr := affine_inj o m (ray_in u) (ray_in v) h
  rw [←F.er] at hr
  exact congrArg (F.model e) (F.r.injOn (F.toRay hu) (F.toRay hv) hr)

theorem cont : ContinuousOn (F.mapPoint e) (F.domain e) := by
  have hr : ContinuousOn (ray m) F.core := by rw [← F.er];exact F.r.continuousOn.mono F.toRay
  exact (affine_cont o m).comp (hr.comp (F.recover_cont e) (F.maps e)) (fun _ _ ↦ ray_in _)

include hc in
theorem opens {V : Set (H × H)} (ho : IsOpen V) (hV : V ⊆ F.domain e) :
    IsOpen (F.mapPoint e '' V) := by
  have hr := F.ray_open (F.recover_open e ho hV)
    (show F.recover e '' V ⊆ F.core from fun _ ⟨z,hz,he⟩ ↦ he ▸ F.maps e (hV hz))
  have ha := affine_open o hc hr (by rintro _ ⟨v,_,rfl⟩;exact ray_in v)
  simpa only [image_image,mapPoint,Function.comp_def] using ha

include hc in
theorem parameter_on {z : H × H} (hz : z ∈ F.domain e) :
    parameter id m J (F.mapPoint e z) = 1 - quad z := by
  obtain ⟨v,hv,rfl⟩ := F.presented e hz
  rw [F.on_model e hv,affine_on o m (ray_in v)]
  change height m (ray m v) = _
  have hd := (outside_card o).trans hc
  rw [height_ray hd,←transformed hd (F.ok hv),←flat_quad e,model,(flat e).apply_symm_apply]

def patch (F : Frame m (Off o)) (hc : Fintype.card J = m) (e : Off o ≃ Fin k) :
    QuadraticPatch (EuclideanSpace ℝ (Fin k)) (parameter id m J) where
  f := F.mapPoint e
  U := F.domain e
  domain := F.domain_open e
  origin := F.domain_zero e
  inj := F.inject e
  cont := F.cont e
  opened _ := F.opens hc e
  over _ := F.parameter_on hc e

end Frame

end BUFM.Singular.Pencil.LogChart
end

end


-- PermutedPatch
section




/-! # The quadratic chart respects all permutations fixing the affine coordinate -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
open Pair.Rotation
namespace Frame
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {o : J}
    (F : Frame m (Off o)) (hc : Fintype.card J = m)
    {k : ℕ} (e : Off o ≃ Fin k)
local notation "H" => EuclideanSpace ℝ (Fin k)

def perm (s : Equiv.Perm J) (h : s o = o) : Equiv.Perm (Off o) :=
  s.subtypeEquiv (fun i ↦ show i ≠ o ↔ s i ≠ o by
    exact ⟨fun hi e ↦ hi (s.injective (e.trans h.symm)),fun hi e ↦ hi ((congrArg s e).trans h)⟩)

theorem relabel {s : Equiv.Perm J} (h : s o = o) (u : Off o → ℂ) (j : J) :
    insertAt o (u ∘ perm s h) j = insertAt o u (s j) := by
  by_cases hj : j = o
  · rw [hj,h,anchor,anchor]
  have ht : s j ≠ o := fun he ↦ hj (s.injective (he.trans h.symm))
  simp only [insertAt,dif_neg hj,dif_neg ht]
  rfl

theorem height_fixed (m : ℕ) (σ : Equiv.Perm (Off o)) (u : Off o → ℂ) :
    height m (u ∘ σ) = height m u := by
  unfold height
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ (u i)^m),Equiv.prod_comp σ u]

def unitRoot (m : ℕ) (J : Type u) : Fermat.Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩

def permutation (m : ℕ) [NeZero m] (s : Equiv.Perm J) :=
  act id (unitRoot m J) s (by simp [unitRoot])

theorem permute_graph {s : Equiv.Perm J} (h : s o = o)
    {u : Off o → ℂ} (hu : u ∈ torus (Off o)) :
    permutation m s (affine o m u) = affine o m (u ∘ perm s h) := by
  have hv : u ∘ perm s h ∈ torus (Off o) := fun i ↦ hu _
  rw [affine_on o m hu,affine_on o m hv]
  change point (actRaw (unitRoot m J) s (by simp [unitRoot]) (graph o m u hu)) = _
  apply congrArg point
  refine Subtype.ext (Prod.ext (height_fixed m _ _).symm (funext fun j ↦ ?_))
  change 1 * insertAt o u (s j) = insertAt o (u ∘ perm s h) j
  rw [one_mul,relabel]

theorem preserves {s : Equiv.Perm J} (h : s o = o) :
    (F.patch hc e).Preserves (permutation m s) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := F.presented e hz
  have hw := F.invariant (perm s h) hv
  refine ⟨_,F.model_mem e hw,F.same_size e v _,?_⟩
  change permutation m s (F.mapPoint e (F.model e v)) =
    F.mapPoint e (F.model e (v ∘ perm s h))
  rw [F.on_model e hv,F.on_model e hw,permute_graph h (ray_in v),ray_permute]

end Frame

end BUFM.Singular.Pencil.LogChart
end

end


-- IntegralDuality
section



/-! # A finite middle lattice from perfect duality -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open LinearMap (BilinForm)
variable {X : Type u} [TopologicalSpace X] {d : ℕ}

structure Duality (X : Type u) [TopologicalSpace X] (d : ℕ) where
  finite : Module.Finite ℤ (H X d)
  pair : BilinForm ℤ (H X d)
  skew : ∀ x y, pair x y = -pair y x
  perfect : Function.Bijective pair

namespace Duality
variable (D : Duality X d)

def intersection : Intersection X d where
  pair := D.pair
  skew := D.skew
  perfect := by
    intro f
    obtain ⟨y,hy⟩ := D.perfect.surjective (-f)
    refine ⟨y,fun x ↦ ?_⟩
    rw [D.skew,hy,LinearMap.neg_apply,neg_neg]

include D in
theorem torsionFree : NoZeroSMulDivisors ℤ (H X d) := by
  constructor
  intro a x h
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  apply D.perfect.injective
  rw [map_zero]
  have h' : a • D.pair x = 0 := by rw [←map_smul,h,map_zero]
  exact (smul_eq_zero.mp h').resolve_left ha

include D in
theorem free : Module.Free ℤ (H X d) := by
  letI := D.finite
  letI := D.torsionFree
  exact Module.free_of_finite_type_torsion_free'

abbrev index (X : Type u) [TopologicalSpace X] (d : ℕ) :=
  ULift.{u} (Fin (Module.finrank ℤ (H X d)))

def basis : (index X d → ℤ) ≃+ H X d :=
  letI := D.finite
  letI := D.free
  (((Module.finBasis ℤ (H X d)).reindex (Equiv.ulift.{u}.symm)).equivFun.symm).toAddEquiv

end Duality

end BUFM.Singular.Central
end

end


-- FiniteInertia
section



/-! # Finite extensions and their inertia fixed subfields -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open scoped TensorProduct
universe a
variable {Q : Type u} [Field Q] {Y : Type v} [Field Y] [Algebra Q Y]
  {R : Type t} [CommRing R] {I : Type a}
  (ι : R →+* Y) (ρ : I → Y →+* Y) (L : IntermediateField Q Y)

def unramifiedPart : Subfield L where
  carrier := {a | ∀ g, ρ g a.val = a.val}
  one_mem' := fun g ↦ map_one _
  zero_mem' := fun g ↦ map_zero _
  mul_mem' := fun {x y} hx hy g ↦ by
    change ρ g (x.val*y.val) = _
    rw [map_mul,hx g,hy g];rfl
  add_mem' := fun {x y} hx hy g ↦ by
    change ρ g (x.val+y.val) = _
    rw [map_add,hx g,hy g];rfl
  inv_mem' := fun {x} hx g ↦ by
    change ρ g x.val⁻¹ = _
    rw [map_inv₀,hx g];rfl
  neg_mem' := fun {x} hx g ↦ by
    change ρ g (-x.val) = _
    rw [map_neg,hx g];rfl

def baseField : unramifiedPart ρ L →+* Y :=
  L.val.toRingHom.comp (unramifiedPart ρ L).subtype

def finiteComparison (i : unramifiedPart ρ L →+* R)
    (hc : ∀ a, ι (i a) = baseField ρ L a) : Prop :=
  letI : Algebra (unramifiedPart ρ L) R := i.toAlgebra
  letI : Algebra (unramifiedPart ρ L) Y := (baseField ρ L).toAlgebra
  let f : R →ₐ[unramifiedPart ρ L] Y := ⟨ι,hc⟩
  let j : L →ₐ[unramifiedPart ρ L] Y := ⟨L.val.toRingHom,fun _ ↦ rfl⟩
  Function.Injective (Algebra.TensorProduct.lift f j fun _ _ ↦ Commute.all _ _)

theorem in_ring (hin : Function.Injective ι)
    (hs : ∀ a : Y, (∀ g, ρ g a = a) → a ∈ Set.range ι) :
    ∃ i : unramifiedPart ρ L →+* R, ∀ a, ι (i a) = baseField ρ L a := by
  choose r hr using fun a : unramifiedPart ρ L ↦ hs (baseField ρ L a) a.property
  refine ⟨⟨⟨⟨r,?_⟩,?_⟩,?_,?_⟩,hr⟩
  · apply hin;rw [hr,map_one,map_one]
  · intro x y;apply hin;rw [map_mul,hr,hr,hr,map_mul]
  · apply hin;rw [hr,map_zero,map_zero]
  · intro x y;apply hin;rw [map_add,hr,hr,hr,map_add]

end BUFM.FixedField
end

end


-- FiniteRatios
section



/-! # Recovering the algebraic intersection from finite base change -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open scoped TensorProduct
universe a
variable {Q : Type u} [Field Q] {Y : Type v} [Field Y] [Algebra Q Y]
  {R : Type t} [CommRing R] {I : Type a}
  (ι : R →+* Y) (ρ : I → Y →+* Y) (L : IntermediateField Q Y)

/-- The finite scalar-extension assertion. It suffices to test a finite
extension in the ambient field, over its own unramified subfield. -/
def onFinite (Q : Type u) [Field Q] [Algebra Q Y] : Prop :=
  ∀ (E : IntermediateField Q Y) [FiniteDimensional Q E]
    (i : unramifiedPart ρ E →+* R) (hc : ∀ a, ι (i a) = baseField ρ E a),
    finiteComparison ι ρ E i hc

theorem finite_ratio (hin : Function.Injective ι)
    (hs : ∀ a : Y, (∀ g, ρ g a = a) → a ∈ Set.range ι)
    (hc : onFinite ι ρ Q) (x : Y) {a b : R} (hn : ι b ≠ 0) (he : x * ι b = ι a)
    (ha : IsAlgebraic Q x) : ∀ g, ρ g x = x := by
  let E := IntermediateField.adjoin Q ({x} : Set Y)
  letI : FiniteDimensional Q E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let y : E := ⟨x,IntermediateField.mem_adjoin_simple_self _ _⟩
  obtain ⟨i,hi⟩ := in_ring ι ρ E hin hs
  letI : Algebra (unramifiedPart ρ E) R := i.toAlgebra
  letI : Algebra (unramifiedPart ρ E) Y := (baseField ρ E).toAlgebra
  let f : R →ₐ[unramifiedPart ρ E] Y := ⟨ι,hi⟩
  let j : E →ₐ[unramifiedPart ρ E] Y := ⟨E.val.toRingHom,fun _ ↦ rfl⟩
  obtain ⟨u,hu⟩ := PositiveBG.ScalarDescent.scalar_of_tensor f j (hc E i hi)
    (x:=y) (a:=a) (b:=b) hn he
  change ∀ g, ρ g y.val = y.val
  rw [← hu]
  exact u.property

end BUFM.FixedField
end

end


-- CompletePD
section


/-! # Completeness of the divided-power series ring via column sums -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


theorem Expands.scale (h : Expands D k q f x) (c : W) (hc : k c ∈ D) :
    Expands D k q (fun i ↦ c * f i) (k c*x) := by
  intro n
  obtain ⟨z,hz,hx⟩ := h n
  refine ⟨k c*z,mul_mem hc hz,?_⟩
  simp only [term,map_mul,mul_assoc,← mul_sum]
  rw [hx]
  simp only [term]
  ring

structure Coordinates (k : W →+* E) (q : W) (D : Subring E) : Prop where
  sum : ∀ f, ∃ x, Expands D k q f x
  unique : ∀ {f x y}, Expands D k q f x → Expands D k q f y → x = y

variable [CharZero E] (B : Base k D)

theorem complete_pd (hc : Coordinates k q D) (ht : Tails p W) :
    Tails p (ring p q B) := by
  intro a
  choose f hf hs using (fun i ↦ show ∃ f : ℕ → W, Null p f ∧ Expands D k q f (a i).val from
    (a i).prop)
  choose c he using fun j ↦ ht (fun i ↦ f i j)
  let b (i j : ℕ) := c j i
  have hb (i j) : b i j = f i j + (p:W)*b (i+1) j := he j i
  choose u hu using fun i ↦ hc.sum (b i)
  refine ⟨fun i ↦ ⟨u i,b i,Null.tails hf hb i,hu i⟩,fun i ↦ Subtype.ext ?_⟩
  change u i = (ring p q B).subtype (a i + (p:ring p q B)*⟨u (i+1),_⟩)
  rw [map_add,map_mul,map_natCast]
  have hx := (hs i).add ((hu (i+1)).scale (p:W) (B.coef _))
  rw [map_natCast,← show b i = (fun j ↦ f i j + (p:W) * b (i+1) j) from funext (hb i)] at hx
  exact hc.unique (hu i) hx


end BUFM.Periods.SeriesRing

end
end


-- FactorialScalars
section



/-! # Integral divided powers of p at every prime -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable [Fact p.Prime]

theorem prime_to_unit {m : ℕ} (h : ¬ p ∣ m) : IsUnit (m:ℤ_[p]) := by
  by_contra hn
  apply h
  have he : (↑p : ℤ) ∣ (↑m : ℤ) :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mp (by simpa using PadicInt.not_isUnit_iff.mp hn)
  exact_mod_cast he

theorem valuation_bound (n : ℕ) : padicValNat p n.factorial ≤ n := by
  have h := (Fact.out : p.Prime).one_lt
  refine le_trans (Nat.le_mul_of_pos_left _ (show 0 < p-1 by omega)) ?_
  rw [sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

theorem factorial_scalar (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (n.factorial:ℤ_[p]) ∣ (p:ℤ_[p])^n := by
  obtain ⟨a,ha⟩ := pow_padicValNat_dvd (p:=p) (n:=n.factorial)
  have hn : ¬p ∣ a := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero n)
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left (p^padicValNat p n.factorial) h) (dvd_of_eq ha.symm)
  have hd : (n.factorial:ℤ_[p]) =
      (p:ℤ_[p])^(padicValNat p n.factorial) * a := by exact_mod_cast ha
  rw [hd]
  refine dvd_trans ?_ (pow_dvd_pow _ (valuation_bound (p:=p) n))
  simpa only [mul_one] using mul_dvd_mul_left ((p:ℤ_[p])^(padicValNat p n.factorial))
    (show (a:ℤ_[p]) ∣ 1 from (prime_to_unit hn).dvd)

variable [CharZero E]

theorem scaled_gamma {A : Subring E} (h : Scaled A p x) (l : ℤ_[p] →+* E)
    (hl : ∀ a, l a ∈ A) (n : ℕ) : x^n / (n.factorial:E) ∈ A := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨u,hu⟩ := factorial_scalar p n
  have he := congrArg l hu
  rw [map_pow,map_natCast,map_mul,map_natCast] at he
  rw [mul_pow,he,mul_assoc,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  exact mul_mem (hl _) (pow_mem hz _)


end BUFM.Periods.SeriesRing

end
end


-- JrRecGeneric
section






/-! # A point algebraic over the fraction field on a nonempty generic fibre -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Generic
open scoped TensorProduct Classical nonZeroDivisors
open Algebra
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 240000
variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]

theorem point [Algebra.FiniteType R S] (hf : Function.Injective (algebraMap R S)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L), Algebra.IsAlgebraic R L ∧
      Function.Injective (algebraMap R L) ∧ Nonempty (S →ₐ[R] L) := by
  let K := FractionRing R
  let T := K ⊗[R] S
  haveI : Module.Flat R K := IsLocalization.flat K R⁰
  haveI : Nontrivial (K ⊗[R] R) := (TensorProduct.rid R K).symm.injective.nontrivial
  haveI : Nontrivial T :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=K) (Algebra.linearMap R S) hf).nontrivial
  obtain ⟨m,hm⟩ := Ideal.exists_maximal T
  let L := T ⧸ m
  letI : Field L := Ideal.Quotient.field m
  haveI : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have ha : Algebra.IsAlgebraic R L := by
    exact ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff R K L).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  exact ⟨L,inferInstance,inferInstance,ha,hi,⟨(Ideal.Quotient.mkₐ R m).comp
    (Algebra.TensorProduct.includeRight : S →ₐ[R] T)⟩⟩

omit [IsDomain R] in
theorem extend [Algebra.IsIntegral R S] (hf : Function.Injective (algebraMap R S))
    {k : Type u} [Field k] [IsAlgClosed k] (g : R →+* k) (hg : Function.Surjective g) :
    ∃ v : S →+* k, ∀ r : R, v (algebraMap R S r) = g r := by
  let P := RingHom.ker g
  haveI : P.IsMaximal := RingHom.ker_isMaximal_of_surjective g hg
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=S) P
    (by intro x hx; rw [hf ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)]; exact Ideal.zero_mem _)
  let e : (R ⧸ P) ≃+* k := RingHom.quotientKerEquivOfSurjective hg
  let w := Ideal.quotientMap Q (algebraMap R S) he.ge
  let z : k →+* S ⧸ Q := w.comp e.symm.toRingHom
  have hz (x : R) : z (g x) = Ideal.Quotient.mk Q (algebraMap R S x) := by
    change w (e.symm (e (Ideal.Quotient.mk P x))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hi : z.IsIntegral := by
    apply RingHom.IsIntegral.tower_top g
    rw [show z.comp g = algebraMap R (S ⧸ Q) from RingHom.ext hz]
    exact Algebra.IsIntegral.isIntegral
  let u := RingEquiv.ofBijective z (IsAlgClosed.ringHom_bijective_of_isIntegral z hi)
  refine ⟨u.symm.toRingHom.comp (Ideal.Quotient.mk Q),fun x ↦ ?_⟩
  change u.symm (Ideal.Quotient.mk Q (algebraMap R S x)) = _
  rw [← hz]
  exact u.symm_apply_apply _

end BUFM.SingleBlock.Components.Generic
end
#print axioms BUFM.SingleBlock.Components.Generic.point
#print axioms BUFM.SingleBlock.Components.Generic.extend

end


-- JrRecSpecialize
section


/-! # A nonempty open subset in the image of a dominant affine morphism -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Generic
open scoped Classical
open Algebra
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {R S L k : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Field L] [Algebra R L] [Field k]
    {g : R →+* k} {w : integralClosure R L →+* k}

def Value (g : R →+* k) (w : integralClosure R L →+* k) (x : L) (a : k) : Prop :=
  ∃ r : R, g r ≠ 0 ∧ ∃ z : integralClosure R L, z.val = algebraMap R L r * x ∧ w z = g r * a

variable (hw : ∀ r : R, w (algebraMap R (integralClosure R L) r) = g r)
    {x y : L} {a b : k}

include hw in
theorem scalar (r : R) : Value g w (algebraMap R L r) (g r) :=
  ⟨1,by rw [map_one]; exact one_ne_zero,algebraMap R (integralClosure R L) r,
    by rw [map_one,one_mul]; rfl,by rw [hw,map_one,one_mul]⟩

include hw in
theorem Value.unique (hx : Value g w x a) (hy : Value g w x b) : a = b := by
  obtain ⟨r,hr,z,hz,he⟩ := hx
  obtain ⟨s,hs,t,ht,hf⟩ := hy
  have eq : algebraMap R (integralClosure R L) s * z = algebraMap R (integralClosure R L) r * t := by
    apply Subtype.ext
    change algebraMap R L s * z.val = algebraMap R L r * t.val
    rw [hz,ht,mul_left_comm]
  have hj := congrArg w eq
  rw [map_mul,map_mul,hw,hw,he,hf,mul_left_comm] at hj
  exact mul_left_cancel₀ hs (mul_left_cancel₀ hr hj)

include hw in
theorem Value.add (hx : Value g w x a) (hy : Value g w y b) : Value g w (x+y) (a+b) := by
  obtain ⟨r,hr,z,hz,he⟩ := hx
  obtain ⟨s,hs,t,ht,hf⟩ := hy
  refine ⟨r*s,by rw [map_mul]; exact mul_ne_zero hr hs,
    algebraMap R _ s * z + algebraMap R _ r * t,?_,?_⟩
  · change algebraMap R L s * z.val + algebraMap R L r * t.val = _
    rw [hz,ht,map_mul,mul_add,mul_left_comm,← mul_assoc,← mul_assoc]
  rw [map_add,map_mul,map_mul,map_mul,hw,hw,he,hf,mul_add,mul_left_comm,← mul_assoc,← mul_assoc]

theorem Value.mul (hx : Value g w x a) (hy : Value g w y b) : Value g w (x*y) (a*b) := by
  obtain ⟨r,hr,z,hz,he⟩ := hx
  obtain ⟨s,hs,t,ht,hf⟩ := hy
  refine ⟨r*s,by rw [map_mul]; exact mul_ne_zero hr hs,z*t,?_,?_⟩
  · change z.val * t.val = _
    rw [hz,ht,map_mul,mul_mul_mul_comm]
  rw [map_mul,map_mul,he,hf,mul_mul_mul_comm]

include hw in
theorem specialize (f : S →ₐ[R] L) {A : Finset S}
    (ha : Algebra.adjoin R (A : Set S) = ⊤)
    (hf : ∀ s ∈ A, ∃ t, Value g w (f s) t) :
    ∃ h : S →+* k, ∀ r, h (algebraMap R S r) = g r := by
  have h0 (s : S) : ∃ t, Value g w (f s) t := by
    have hs : s ∈ Algebra.adjoin R (A : Set S) := by rw [ha]; exact Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem z hz => exact hf z hz
    | algebraMap r => rw [f.commutes]; exact ⟨_,scalar hw r⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ⟨_,Value.add hw hx.choose_spec hy.choose_spec⟩
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact ⟨_,Value.mul hx.choose_spec hy.choose_spec⟩
  choose h hv using h0
  have hsc (r : R) : h (algebraMap R S r) = g r := by
    have he := hv (algebraMap R S r)
    rw [f.commutes] at he
    exact Value.unique hw he (scalar hw r)
  let φ : S →+* k := {
    toFun := h
    map_one' := by simpa using hsc 1
    map_zero' := by simpa using hsc 0
    map_add' := fun x y ↦ Value.unique hw (hv _) (by rw [map_add]; exact Value.add hw (hv x) (hv y))
    map_mul' := fun x y ↦ Value.unique hw (hv _) (by rw [map_mul]; exact Value.mul (hv x) (hv y)) }
  exact ⟨φ,hsc⟩

theorem open_image [IsDomain R] [Algebra.FiniteType R S]
    (hf : Function.Injective (algebraMap R S)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (k : Type u) [Field k] [IsAlgClosed k] (g : R →+* k),
      Function.Surjective g → g r ≠ 0 →
      ∃ h : S →+* k, ∀ x, h (algebraMap R S x) = g x := by
  obtain ⟨L,_,_,_,hi,⟨f⟩⟩ := point hf
  obtain ⟨A,hA⟩ := (inferInstance : Algebra.FiniteType R S).1
  obtain ⟨r,hr,he⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (A.image f)
  refine ⟨r,hr,?_⟩
  intro k _ _ g hg hu
  let C := integralClosure R L
  have hinj : Function.Injective (algebraMap R C) := by
    intro a b e
    exact hi (congrArg Subtype.val e)
  obtain ⟨w,hw⟩ := extend hinj g hg
  apply specialize hw f hA
  intro x hx
  have htx := he _ (Finset.mem_image_of_mem f hx)
  rw [Algebra.smul_def] at htx
  let z : C := ⟨algebraMap R L r * f x,htx⟩
  exact ⟨w z / g r,r,hu,z,rfl,(mul_div_cancel₀ _ hu).symm⟩

end BUFM.SingleBlock.Components.Generic
end
#print axioms BUFM.SingleBlock.Components.Generic.open_image

end


-- JrRecQuotient
section


/-! # Connectedness under a quotient with connected kernel -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

def pull (f : H →* GL κ k) (B : Subgroup (GL κ k)) : Subgroup (GL ι k) :=
  (B.comap f).map H.subtype

def push (f : H →* GL κ k) (L : Subgroup (GL ι k)) : Subgroup (GL κ k) :=
  (L.subgroupOf H).map f

theorem sub (f : H →* GL κ k) (B : Subgroup (GL κ k)) : pull f B ≤ H :=
  Subgroup.map_subtype_le _

theorem sub' (f : H →* GL κ k) (L : Subgroup (GL ι k)) : push f L ≤ f.range :=
  Subgroup.map_le_range _ _

theorem mono (f : H →* GL κ k) (h : B ≤ P) : pull f B ≤ pull f P :=
  Subgroup.map_mono (Subgroup.comap_mono h)

theorem mono_push (f : H →* GL κ k) {D : Subgroup (GL ι k)} (h : L ≤ D) :
    push f L ≤ push f D := Subgroup.map_mono (Subgroup.comap_mono h)

theorem subgroup_pull (f : H →* GL κ k) (B : Subgroup (GL κ k)) :
    (pull f B).subgroupOf H = B.comap f :=
  Subgroup.comap_map_eq_self_of_injective H.subtype_injective _

theorem push_pull (h : B ≤ f.range) : push f (pull f B) = B := by
  rw [push,subgroup_pull,Subgroup.map_comap_eq_self h]

theorem pull_push (hl : L ≤ H) (hk : pull f ⊥ ≤ L) : pull f (push f L) = L := by
  have h : f.ker ≤ L.subgroupOf H := Subgroup.map_le_iff_le_comap.mp hk
  rw [pull,push,Subgroup.comap_map_eq_self h,Subgroup.map_subgroupOf_eq_of_le hl]

theorem relindex (hb : B ≤ f.range) (P : Subgroup (GL κ k)) :
    (pull f P).relindex (pull f B) = P.relindex B := by
  rw [← Subgroup.relindex_subgroupOf (sub f B),subgroup_pull,subgroup_pull,
    Subgroup.relindex_comap,Subgroup.map_comap_eq_self hb]

/-- On the Zariski quotient, a subgroup is closed iff its preimage is closed. -/
def QuotientMap (f : H →* GL κ k) : Prop :=
  ∀ B : Subgroup (GL κ k), B ≤ f.range → (hull (pull f B) = pull f B ↔ hull B = B)

theorem QuotientMap.connected (h : QuotientMap f) (hk : Soluble (pull f ⊥))
    (hb : B ≤ f.range) (hc : Connected B) : Connected (pull f B) := by
  intro D hd hz hi
  have hn : pull f ⊥ ≤ D := by
    have he : hull (D ⊓ pull f ⊥) = D ⊓ pull f ⊥ := by
      apply le_antisymm _ (le_hull _)
      exact le_inf ((hull_mono inf_le_left).trans hz.le)
        ((hull_mono inf_le_right).trans hk.closed.le)
    have hfi : (D ⊓ pull f ⊥).relindex (pull f ⊥) ≠ 0 := by
      rw [Subgroup.inf_relindex_right]
      exact mt (Subgroup.relindex_eq_zero_of_le_right (mono f bot_le)) hi
    exact (hk.connected _ inf_le_right he hfi).trans inf_le_left
  have he := pull_push (hd.trans (sub f B)) hn
  have hz' : hull (push f D) = push f D := (h _ (sub' f D)).mp (by rw [he,hz])
  have hi' : (push f D).relindex B ≠ 0 := by rwa [← relindex hb,he]
  have hle : push f D ≤ B := (mono_push f hd).trans (push_pull hb).le
  exact (mono f (hc _ hle hz' hi')).trans he.le

theorem QuotientMap.connected_image (h : QuotientMap f)
    (hl : L ≤ H) (hk : pull f ⊥ ≤ L) (hc : Connected L) : Connected (push f L) := by
  intro D hd hz hi
  have hz' := (h _ (hd.trans (sub' f L))).mpr hz
  have he := pull_push hl hk
  have hi' : (pull f D).relindex L ≠ 0 := by
    have hfi := relindex (sub' f L) D
    rw [he] at hfi
    rwa [hfi]
  have hle : L ≤ pull f D := hc _ ((mono f hd).trans he.le) hz' hi'
  exact (mono_push f hle).trans (push_pull (hd.trans (sub' f L))).le

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.QuotientMap.connected
#print axioms BUFM.SingleBlock.Components.Algebraic.QuotientMap.connected_image

end


-- JrRecBorelLift
section


/-! # Pulling a Borel subgroup back through the radical quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

theorem at_pull (f : H →* GL κ k) (B : Subgroup (GL κ k)) (x : H) :
    x.val ∈ pull f B ↔ f x ∈ B :=
  show x ∈ (pull f B).subgroupOf H ↔ _ by rw [subgroup_pull]; rfl

theorem soluble_pull (hk : IsSolvable (pull f ⊥)) (hs : IsSolvable B) :
    IsSolvable (pull f B) := by
  let i := Subgroup.inclusion (mono f (show (⊥ : Subgroup _) ≤ B from bot_le))
  let q := f.comp (Subgroup.inclusion (sub f B))
  let g : pull f B →* B := q.codRestrict B fun x ↦
    (at_pull f B (Subgroup.inclusion (sub f B) x)).mp x.property
  apply solvable_of_ker_le_range i g
  intro x hx
  have ht := (at_pull f ⊥ (Subgroup.inclusion (sub f B) x)).mpr
    (show f (Subgroup.inclusion (sub f B) x) = 1 from
      congrArg Subtype.val (show g x = 1 from hx))
  exact ⟨⟨x.val,ht⟩,rfl⟩

theorem soluble_push (hl : L ≤ H) (hs : IsSolvable L) : IsSolvable (push f L) := by
  let q := f.comp (Subgroup.inclusion hl)
  let g : L →* push f L := q.codRestrict _ fun x ↦
    ⟨Subgroup.inclusion hl x,x.property,rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x.val,hx⟩,rfl⟩
  exact solvable_of_surjective hg

theorem QuotientMap.borel (h : QuotientMap f) (hk : geometricSoluble (pull f ⊥))
    (hb : geometricBorel f.range B) : geometricBorel H (pull f B) := by
  have ht := (geometricSoluble_iff _).mp hk
  have hB := (geometricBorel_iff _ _).mp hb
  apply (geometricBorel_iff _ _).mpr
  refine ⟨⟨(h _ hB.sub).mpr hB.closed,h.connected ht hB.sub hB.connected,
    soluble_pull ht.soluble hB.soluble⟩,sub f B,?_⟩
  intro D hd hs hz
  have hn := (mono f bot_le).trans hd
  have he := pull_push hs hn
  have hm : B ≤ push f D := (push_pull hB.sub).ge.trans (mono_push f hd)
  have hp : Soluble (push f D) :=
    ⟨(h _ (sub' f D)).mp (by rw [he,hz.closed]),h.connected_image hs hn hz.connected,
      soluble_push hs hz.soluble⟩
  exact he.ge.trans (mono f (hB.maximal _ hm (sub' f D) hp))

theorem normal (f : H →* GL κ k) : H ≤ (pull f ⊥).normalizer := by
  intro x hx
  let a : H := ⟨x,hx⟩
  have conj (b : H) {y : GL ι k} (hy : y ∈ pull f ⊥) :
      b.val * y * b.val⁻¹ ∈ pull f ⊥ := by
    let t : H := ⟨y,sub f ⊥ hy⟩
    have hf : f t = 1 := (at_pull f ⊥ t).mp hy
    exact (at_pull f ⊥ (b * t * b⁻¹)).mpr (by rw [map_mul,map_mul,hf,map_inv,mul_one,mul_inv_cancel]; exact Subgroup.one_mem _)
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨conj a,fun hy ↦ ?_⟩
  have ht : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ ∈ pull f ⊥ := conj a⁻¹ hy
  simpa [mul_assoc] using ht

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.QuotientMap.borel
#print axioms BUFM.SingleBlock.Components.Algebraic.normal

end


-- JrRecCoordinates
section



/-! # Algebraic maps of closed matrix groups and their coordinate rings -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

/-- A morphism on the closed embedding by the entries and the inverse entries. -/
def Regular (f : H →* GL κ k) : Prop :=
  ∃ q : Pol κ k →ₐ[k] Pol ι k, ∀ (x : H) (p : Pol κ k),
    plug x.val (q p) = plug (f x) p

theorem Regular.preimage (hf : Regular f) (hh : hull H = H) (hb : hull B = B) :
    hull (pull f B) = pull f B := by
  obtain ⟨q,hq⟩ := hf
  refine le_antisymm ?_ (le_hull _)
  intro x hx
  let z : H := ⟨x,hh.le (hull_mono (sub f B) hx)⟩
  apply (at_pull f B z).mpr
  apply hb.le
  intro p hp
  rw [← hq]
  apply hx
  rintro y ⟨t,ht,rfl⟩
  exact (hq t _).trans (hp _ ht)

theorem matrix_point (φ : Pol ι k →+* k) (hφ : ∀ c, φ (C c) = c)
    (he : ∀ p ∈ equations L, φ p = 0) (hl : hull L = L) :
    ∃ x ∈ L, ∀ p, plug x p = φ p := by
  let X := φ.mapMatrix (genericMatrix false)
  let Y := φ.mapMatrix (genericMatrix true)
  have h (A B : Matrix ι ι (Pol ι k))
      (hab : ∀ x ∈ L, (plug x).mapMatrix A * (plug x).mapMatrix B = 1) :
      φ.mapMatrix A * φ.mapMatrix B = 1 := by
    have hh : φ.mapMatrix (A * B - 1) = 0 := by
      ext i j
      change φ ((A * B - 1) i j) = 0
      apply he
      intro x hx
      change (plug x).mapMatrix (A * B - 1) i j = 0
      rw [map_sub,map_mul,map_one,hab x hx,sub_self,Matrix.zero_apply]
    rw [map_sub,map_mul,map_one,sub_eq_zero] at hh
    exact hh
  let x : GL ι k := ⟨X,Y,h _ _ (by intro x _; rw [eval_direct,eval_reverse,x.val_inv]),
    h _ _ (by intro x _; rw [eval_reverse,eval_direct,x.inv_val])⟩
  have hplug : plug x = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (aeval_C (coords x) c).trans (hφ c).symm
    rintro ⟨b,i,j⟩
    exact (aeval_X (coords x) (b,i,j)).trans (by cases b <;> rfl)
  refine ⟨x,hl.le ?_,fun p ↦ DFunLike.congr_fun hplug p⟩
  intro p hp
  rw [hplug,he p hp]

abbrev coord (L : Subgroup (GL ι k)) := Pol ι k ⧸ equations L

theorem induced (hf : Regular f) (hl : L ≤ H) :
    ∃ q : Pol κ k →ₐ[k] Pol ι k, (∀ (x : H) (p : Pol κ k), plug x.val (q p) = plug (f x) p) ∧
      ∀ p, p ∈ equations (push f L) ↔ q p ∈ equations L := by
  obtain ⟨q,hq⟩ := hf
  refine ⟨q,hq,fun p ↦ ⟨?_,?_⟩⟩
  · intro h x hx
    exact (hq ⟨x,hl hx⟩ p).trans (h _ ⟨⟨x,hl hx⟩,hx,rfl⟩)
  rintro h _ ⟨x,hx,rfl⟩
  exact (hq x p).symm.trans (h _ hx)

theorem Regular.prime (hf : Regular f) (hl : L ≤ H) (hp : (equations L).IsPrime) :
    (equations (push f L)).IsPrime := by
  obtain ⟨q,_,he⟩ := induced hf hl
  rw [show equations (push f L) = (equations L).comap q from Ideal.ext he]
  exact hp.comap _

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.matrix_point
#print axioms BUFM.SingleBlock.Components.Algebraic.Regular.prime

end


-- JrRecDominant
section


/-! # A dense group image with a nonempty relative open subset is the whole group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

theorem closed_of_open {p : Pol κ k} (hp : p ∉ equations B)
    (hr : ∀ t ∈ hull B, plug t p ≠ 0 → t ∈ B) : hull B = B := by
  refine le_antisymm ?_ (le_hull _)
  intro y hy
  obtain ⟨q,hq⟩ := ((morph_const y).mul morph_id).pull p
  by_contra hn
  have hs : q ∈ equations B := by
    intro x hx
    rw [hq,id_eq]
    by_contra h
    have hmul := hr _ ((hull B).mul_mem hy (le_hull _ hx)) h
    exact hn ((mul_inv_cancel_right y x) ▸ B.mul_mem hmul (B.inv_mem hx))
  apply hp
  intro x hx
  have he : plug (y⁻¹*x) q = 0 :=
    ((hull B).mul_mem ((hull B).inv_mem hy) (le_hull _ hx) : Satisfies B (y⁻¹*x)) _ hs
  rwa [hq,id_eq,mul_inv_cancel_left] at he

variable [IsAlgClosed k]
theorem Regular.closed_connected_image (hf : Regular f) (hl : L ≤ H)
    (hc : hull L = L) (hp : (equations L).IsPrime) : hull (push f L) = push f L := by
  obtain ⟨q,hq,he⟩ := induced hf hl
  let J := push f L
  haveI : (equations J).IsPrime := hf.prime hl hp
  let π := Ideal.Quotient.mkₐ k (equations L)
  let σ := Ideal.Quotient.mkₐ k (equations J)
  let θ : coord J →ₐ[k] coord L := Ideal.Quotient.liftₐ _ (π.comp q)
    (fun p h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((he p).mp h))
  letI : Algebra (coord J) (coord L) := θ.toRingHom.toAlgebra
  letI : IsScalarTower k (coord J) (coord L) :=
    IsScalarTower.of_algebraMap_eq (fun c ↦ (θ.commutes c).symm)
  haveI : Algebra.FiniteType (coord J) (coord L) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have hi : Function.Injective (algebraMap (coord J) (coord L)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he p).mpr (Ideal.Quotient.eq_zero_iff_mem.mp ht))
  obtain ⟨r,hr,ho⟩ := Generic.open_image hi
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  apply closed_of_open (p:=p) (fun H ↦ hr (Ideal.Quotient.eq_zero_iff_mem.mpr H))
  intro y hy hy'
  let g : coord J →ₐ[k] k := Ideal.Quotient.liftₐ _ (aeval (coords y)) (fun p h ↦ hy _ h)
  have hg : Function.Surjective g.toRingHom := by
    intro a
    exact ⟨σ (C a),aeval_C (coords y) a⟩
  obtain ⟨w,hw⟩ := ho k g.toRingHom hg hy'
  let t := w.comp π.toRingHom
  have hφ : ∀ c, t (C c) = c := by
    intro c
    change w (algebraMap k (coord L) c) = c
    rw [← θ.commutes c]
    exact (hw (algebraMap k (coord J) c)).trans (g.commutes c)
  have hv : ∀ p ∈ equations L, t p = 0 := by
    intro a ha
    change w (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  obtain ⟨x,hx,ht⟩ := matrix_point t hφ hv hc
  let z : H := ⟨x,hl hx⟩
  have heq : f z = y := by
    apply Units.ext
    ext i j
    have hh (a : Pol κ k) : plug (f z) a = plug y a :=
      (hq z a).symm.trans ((ht (q a)).trans (hw (σ a)))
    exact (aeval_X (coords (f z)) (false,i,j)).symm.trans ((hh _).trans (aeval_X (coords y) _))
  exact ⟨z,hx,heq⟩

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.Regular.closed_connected_image

end


-- JrRecClosedImage
section



/-! # Closed images on algebraically closed points -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [dd : DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

variable [IsAlgClosed k]

theorem Regular.closed_image (hf : Regular f) (hl : L ≤ H) (hc : hull L = L) :
    hull (push f L) = push f L := by
  let o := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  have he : o.toDecidableEq = dd := Subsingleton.elim _ _
  subst dd
  obtain ⟨N,_,_,hn⟩ := minimal_hull L.subtype
  let D := hull (N.map L.subtype)
  have hd : D ≤ L := (hull_mono (Subgroup.map_subtype_le _)).trans hc.le
  have hz : hull D = D := hull_closed _
  have hp : (equations D).IsPrime := primeOfConnected hz (connected_hull hn)
  have hD := hf.closed_connected_image (hd.trans hl) hz hp
  let G := L ⧸ N
  letI : Fintype G := Subgroup.fintypeQuotientOfFiniteIndex
  let g := f.comp (Subgroup.inclusion hl)
  let r (i : G) := g i.out
  have hrep : ∀ y ∈ push f L, ∃ i, (r i)⁻¹ * y ∈ push f D := by
    rintro _ ⟨x,hx,rfl⟩
    let a : L := ⟨x.val,hx⟩
    let i : G := QuotientGroup.mk a
    have he : i.out⁻¹ * a ∈ N := QuotientGroup.eq.mp (Quotient.out_eq i)
    refine ⟨i,Subgroup.inclusion hl (i.out⁻¹ * a),?_,?_⟩
    · exact le_hull _ ⟨_,he,rfl⟩
    change g (i.out⁻¹ * a) = (g i.out)⁻¹ * g a
    rw [map_mul,map_inv]
  refine le_antisymm ?_ (le_hull _)
  intro y hy
  obtain ⟨i,hi⟩ := finite_union_of_cosets r hrep hy
  have hi' := mono_push f hd (hD.le hi)
  have hr : r i ∈ push f L := ⟨Subgroup.inclusion hl i.out,i.out.property,rfl⟩
  exact (mul_inv_cancel_left (r i) y) ▸ (push f L).mul_mem hr hi'

theorem Regular.quotient (hf : Regular f) (hh : hull H = H) : QuotientMap f := by
  intro B hb
  refine ⟨fun h ↦ ?_,hf.preimage hh⟩
  have he := hf.closed_image (sub f B) h
  rwa [push_pull hb] at he

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.Regular.quotient

end
