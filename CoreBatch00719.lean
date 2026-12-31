import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Lifts
import CoreBatch00621


-- OrbitInterpolation
section



/-! # Equivariant interpolation on a finite orbit -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {Y : Type v} [Field Y] {G : Type t} [Group G]
  (ρ : G →* (Y ≃+* Y)) {z y : Y}
  {S : Finset Y} (hS : ∀ a : Y, a ∈ S ↔ ∃ g : G, ρ g z = a)

theorem orbit_function (h : ∀ g : G, ρ g z = z → ρ g y = y) :
    ∃ r : Y → Y, ∀ g, r (ρ g z) = ρ g y := by
  have hf : Function.FactorsThrough (fun g ↦ ρ g y) (fun g ↦ ρ g z) := by
    intro a b he
    have hh : ρ (b⁻¹*a) z = z := by
      rw [map_mul,map_inv]
      change (ρ b).symm (ρ a z) = z
      exact (congrArg (ρ b).symm he).trans ((ρ b).symm_apply_apply _)
    have ha := h (b⁻¹*a) hh
    rw [map_mul,map_inv] at ha
    exact (ρ b).symm_apply_eq.mp ha
  exact ⟨_,hf.extend_apply id⟩

include hS in
theorem orbit_interpolate (h : ∀ g : G, ρ g z = z → ρ g y = y) :
    ∃ f : Y[X], f.degree < S.card ∧ ∀ g : G, f.eval (ρ g z) = ρ g y := by
  obtain ⟨r,hr⟩ := orbit_function ρ h
  have hv : Set.InjOn (id : Y → Y) S := Function.injective_id.injOn
  refine ⟨Lagrange.interpolate S id r,Lagrange.degree_interpolate_lt r hv,?_⟩
  intro g
  exact (Lagrange.eval_interpolate_at_node r hv ((hS _).mpr ⟨g,rfl⟩)).trans (hr g)

include hS in
theorem unchanged_interpolant {f : Y[X]} (hd : f.degree < S.card)
    (he : ∀ g : G, f.eval (ρ g z) = ρ g y) (g : G) :
    f.map (ρ g).toRingHom = f := by
  apply eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt hd) hd
  intro a ha
  obtain ⟨t,rfl⟩ := (hS _).mp ha
  obtain ⟨b,rfl⟩ := (Equiv.mulLeft g).surjective t
  change (f.map _).eval (ρ (g*b) z) = f.eval (ρ (g*b) z)
  rw [he (g*b),map_mul]
  change (f.map _).eval ((ρ g).toRingHom (ρ b z)) = (ρ g).toRingHom (ρ b y)
  rw [eval_map,eval₂_hom,he]

end BUFM.FixedField
end

end


-- OrbitDescent
section


/-! # Descent to the field of invariants -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {Y : Type v} [Field Y] {G : Type t} [Group G]
  (ρ : G →* (Y ≃+* Y)) {z y : Y}
  {S : Finset Y} (hS : ∀ a : Y, a ∈ S ↔ ∃ g : G, ρ g z = a)

variable {k : Type u} [Field k] (j : k →+* Y)
include hS in
theorem interpolate_over_fixed
    (fixed : ∀ c : Y, (∀ g, ρ g c = c) → c ∈ Set.range j)
    (h : ∀ g : G, ρ g z = z → ρ g y = y) :
    ∃ f : k[X], f.degree < S.card ∧ f.eval₂ j z = y := by
  obtain ⟨f,hd,he⟩ := orbit_interpolate ρ hS h
  have hh : f ∈ lifts j := by
    refine (lifts_iff_coeff_lifts _).mpr ?_
    intro n
    apply fixed
    intro g
    have H := congrArg (fun r : Y[X] ↦ r.coeff n) (unchanged_interpolant ρ hS hd he g)
    exact (coeff_map _ _).symm.trans H
  obtain ⟨r,hr⟩ := (mem_lifts _).mp hh
  refine ⟨r,?_,?_⟩
  · rw [← degree_map_eq_of_injective j.injective r,hr]
    exact hd
  · rw [eval₂_eq_eval_map,hr]
    have he' := he 1
    rw [map_one] at he'
    exact he'

include hS in
theorem zero_polynomial {R : Type*} [CommRing R] {ι : R →+* Y}
    (hi : Function.Injective ι) (f : R[X]) (hd : f.degree < S.card)
    (he : ∀ g : G, (f.map ι).eval (ρ g z) = 0) : f = 0 := by
  apply Polynomial.map_injective ι hi
  rw [Polynomial.map_zero]
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero S (degree_map_le.trans_lt hd) ?_
  intro a ha
  obtain ⟨g,rfl⟩ := (hS _).mp ha
  exact he g

end BUFM.FixedField
end

end


-- ModularHomology
section


/-! Reduction of the discrete homology sheets and descent of transport. -/

noncomputable section
namespace BUFM.Singular.LocalSystem
open Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w

def modRelation (N : ℕ) (A : Type*) [AddCommGroup A] : Setoid A where
  r x y := ∃ a : A, (N : ℤ) • a = x - y
  iseqv := by
    constructor
    · intro x
      exact ⟨0,by simp⟩
    · rintro x y ⟨a,ha⟩
      exact ⟨-a,by rw [smul_neg,ha,neg_sub]⟩
    · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [smul_add,ha,hb,sub_add_sub_cancel]⟩

@[ext] structure ModSheet (N : ℕ) (X : Type*) [TopologicalSpace X] (n : ℕ) where
  val : Quotient (modRelation N (H X n))

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (N : ℕ)

instance : TopologicalSpace (ModSheet N X n) := ⊥
instance : DiscreteTopology (ModSheet N X n) := ⟨rfl⟩

def reduce (x : Sheet X n) : ModSheet N X n := ⟨Quotient.mk _ x.val⟩

theorem reduce_surjective : Function.Surjective (reduce (X:=X) (n:=n) N) := by
  rintro ⟨v⟩
  obtain ⟨a,rfl⟩ := Quotient.exists_rep v
  exact ⟨⟨a⟩,rfl⟩

theorem reduce_iff (x y : Sheet X n) :
    reduce N x = reduce N y ↔ ∃ a : H X n, (N : ℤ) • a = x.val - y.val := by
  constructor
  · intro h
    exact Quotient.exact (congrArg ModSheet.val h)
  · intro h
    exact ModSheet.ext (Quotient.sound h)

def modAct (f : C(X,Y)) (v : ModSheet N X n) : ModSheet N Y n :=
  ⟨Quotient.map (push n f) (by
    rintro x y ⟨a,ha⟩
    exact ⟨push n f a,by rw [← map_zsmul,ha,map_sub]⟩) v.val⟩

theorem modAct_reduce (f : C(X,Y)) (v : Sheet X n) :
    modAct N f (reduce N v) = reduce N (act f v) := rfl

end BUFM.Singular.LocalSystem
end

end


-- ReducedLocalSystem
section


/-! The fibrewise quotient of the integral local system, constructed in charts. -/

noncomputable section
namespace BUFM.Singular.LocalSystem.Atlas
open Set Topology
open scoped Classical
set_option maxHeartbeats 3500000
universe u v w
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B} {n : ℕ}
    (D : Atlas p F) (N : ℕ)

def modShift (i j b : B) : ModSheet N F n → ModSheet N F n :=
  modAct N (D.express (trivial p) i j b)

theorem modShift_reduce (i j b : B) (v : Sheet F n) :
    D.modShift N i j b (reduce N v) = reduce N (D.shift (trivial p) i j b v) :=
  modAct_reduce N _ v

theorem modSame (i b : B) (v : ModSheet N F n) : D.modShift N i i b v = v := by
  obtain ⟨x,rfl⟩ := reduce_surjective N v
  rw [D.modShift_reduce,D.same]

theorem modPre (i j k b : B) (v : ModSheet N F n) :
    D.modShift N j k b (D.modShift N i j b v) = D.modShift N i k b v := by
  obtain ⟨x,rfl⟩ := reduce_surjective N v
  rw [D.modShift_reduce,D.modShift_reduce,D.modShift_reduce,D.pre]

variable [LocPathConnectedSpace B]

theorem modShift_continuous (i j : B) (n : ℕ) :
    ContinuousOn (fun t : B × ModSheet N F n ↦ D.modShift N i j t.1 t.2)
      (D.domain (trivial p) i j ×ˢ univ) := by
  obtain ⟨s,hs⟩ := (reduce_surjective (X:=F) (n:=n) N).hasRightInverse
  have hc : Continuous s := continuous_of_discreteTopology
  have hr : Continuous (reduce (X:=F) (n:=n) N) := continuous_of_discreteTopology
  let g : B × ModSheet N F n → B × Sheet F n := fun t ↦ (t.1,s t.2)
  have hg : Continuous g := continuous_fst.prodMk (hc.comp continuous_snd)
  have ht : MapsTo g (D.domain (trivial p) i j ×ˢ univ)
      (D.domain (trivial p) i j ×ˢ univ) := fun t h ↦ ⟨h.1,mem_univ _⟩
  apply (hr.comp_continuousOn ((D.shift_continuous (trivial p) i j n).comp hg.continuousOn ht)).congr
  intro t _
  change D.modShift N i j t.1 t.2 = reduce N (D.shift (trivial p) i j t.1 (s t.2))
  rw [← D.modShift_reduce,hs t.2]

def modCore (n : ℕ) : FiberBundleCore B B (ModSheet N F n) where
  baseSet i := (D.e i).baseSet
  isOpen_baseSet i := (D.e i).open_baseSet
  indexAt := id
  mem_baseSet_at := D.covers
  coordChange := D.modShift N
  coordChange_self i b _ := D.modSame N i b
  continuousOn_coordChange i j := D.modShift_continuous N i j n
  coordChange_comp i j k b _ := D.modPre N i j k b

abbrev ModTotal (n : ℕ) := (D.modCore N n).TotalSpace

def modπ (n : ℕ) : D.ModTotal N n → B := (D.modCore N n).proj

theorem modCover (n : ℕ) : IsCoveringMap (D.modπ N n) :=
  IsCoveringMap.mk _ (fun _ ↦ ModSheet N F n) (D.modCore N n).localTriv D.covers

def reduction (n : ℕ) (t : D.Total n) : D.ModTotal N n := ⟨t.1,reduce N t.2⟩

theorem reduction_continuous (n : ℕ) : Continuous (D.reduction N n) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let i := t.1
  let a := (D.core n).localTriv i
  let d := (D.modCore N n).localTriv i
  have hx : t ∈ a.source := a.mem_source.mpr (D.covers _)
  have hy : D.reduction N n ⁻¹' d.source ∈ 𝓝 t := by
    rw [d.source_eq]
    exact (D.isCover n).continuous.continuousAt
      (d.open_baseSet.mem_nhds (D.covers _))
  have h := a.toPartialHomeomorph.continuousAt hx
  refine (d.toPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hy).mpr ?_
  have hr : Continuous (reduce (X:=F) (n:=n) N) := continuous_of_discreteTopology
  exact h.fst.prodMk (hr.continuousAt.comp h.snd)

def modLabel (n : ℕ) (b : B) : ModSheet N F n ≃ Over (D.modπ N n) b where
  toFun x := ⟨⟨b,x⟩,rfl⟩
  invFun z := z.val.2
  left_inv x := rfl
  right_inv z := by
    rcases z with ⟨⟨a,x⟩,h⟩
    change a = b at h
    subst b
    rfl

end BUFM.Singular.LocalSystem.Atlas
end

end
