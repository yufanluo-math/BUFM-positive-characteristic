import CoreBatch00604
import CoreBatch00595
import CoreBatch00615
import CoreBatch00597
import CoreBatch00589


-- RadicalNormalization
section





/-! # The canonical modulus descends to the lattice of the minimal parabolic -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup MeasureTheory
universe u v
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 410000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {n : ℕ}

structure Realization (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (n : ℕ) where
  I : Iwasawa K n
  U : FibreData (I.chart ho hc)
  closed : IsClosed (U.N : Set G)
  matrix : IntegralModel U
  residue : ∃ p : ℕ, 0 < p ∧ ‖(p : matrix.E)‖ < 1
  detect : ∀ g : G, HalfCuts.integral (matrix.ρ g) → HalfCuts.integral (matrix.ρ g⁻¹) → g ∈ K

namespace Realization
variable {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)} (R : Realization ho hc n)

theorem integral_power (a : R.U.N) : ∃ m : ℕ, 0 < m ∧ a.val^m ∈ K := by
  obtain ⟨p,hp,hs⟩ := R.residue
  have h (x : R.U.N) :=
    unit_power (R.matrix.radical x).1 (R.matrix.radical x).2 hp hs
  obtain ⟨r,hr,hr'⟩ := ((h a).and (h a⁻¹)).exists
  refine ⟨_,exponent_pos hp R.matrix.N r,R.detect _ ?_ ?_⟩
  · rw [map_pow]
    exact hr
  · rw [← inv_pow,map_pow]
    exact hr'

theorem through (p : R.I.P) :
    letI := R.I.space ho hc
    delta p = delta (R.I.lift (R.I.degree p)) := by
  letI := R.I.space ho hc
  obtain ⟨a,k,e⟩ := R.U.decompose p
  obtain ⟨q,hq⟩ : ∃ q : R.I.P, q.val = a.val := by
    obtain ⟨q,hq,_⟩ := R.U.in_kernel a
    exact ⟨q,hq⟩
  obtain ⟨m,hm,hk⟩ := R.integral_power a
  have ht : q^m ∈ R.I.H := by
    change q.val^m ∈ K
    rw [hq]
    exact hk
  let b := R.I.lift (R.I.degree p)
  have he : p.val = b.val*q.val*k.val := by rw [hq];exact e
  have h₁ : (b*q)⁻¹*p ∈ R.I.H := by
    change (b.val*q.val)⁻¹*p.val ∈ K
    rw [he,inv_mul_cancel_left]
    exact k.property
  have e₁ := delta_one (R.I.opened ho) (R.I.compacted hc) h₁
  have e₂ := delta_power (R.I.opened ho) (R.I.compacted hc) hm ht
  calc
    delta p = delta ((b*q)*((b*q)⁻¹*p)) := by rw [mul_inv_cancel_left]
    _ = delta b := by rw [delta_mul,e₁,mul_one,delta_mul,e₂,mul_one]

theorem lattice : Lattice R.I.P.subtype K R.I.degree R.I.lift :=
  ⟨R.I.mul,fun a ↦ R.I.integral a.val a.property,R.I.right⟩

theorem normalized :
    Normalized R.I.P.subtype K R.I.degree (R.I.chart ho hc).half := by
  refine ⟨Subtype.val_injective,R.lattice.units,?_⟩
  intro p
  letI := R.I.space ho hc
  have hk := R.I.opened ho
  have hl := R.I.compacted hc
  refine ⟨(R.I.chart ho hc).positive _,size_pos hl (open_turn hk p),?_⟩
  change (mass R.I.H p : ℝ)*(Real.sqrt (delta (R.I.lift (R.I.degree p))))^2 =
    (mass R.I.H p⁻¹ : ℝ)
  rw [Real.sq_sqrt (delta_pos _).le,← R.through p,delta_mass hk hl p]

end Realization

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WeylIdentity
section




/-! # Weyl symmetry of the normalized Satake integral from the elementary Levi subgroups -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup MeasureTheory
universe u v
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 410000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {n : ℕ}

open FiniteOrbit

structure Based (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (n : ℕ)
    extends Realization ho hc n where
  simple : ∀ s, Basic n s → Nonempty (RankOne I.P.subtype K I.degree I.lift s)

namespace Based
variable {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)} (A : Based ho hc n)

abbrev D := A.I.chart ho hc

theorem single (s : Weight (Fin n) → Weight (Fin n)) (hs : Basic n s)
    (x y : Weight (Fin n)) :
    A.U.integralValue x (s y) = A.U.integralValue x y := by
  obtain ⟨R⟩ := A.simple s hs
  have h := (R.wall A.lattice hs.zero hs.twice).invariant
    (FiniteOrbit.action ho hc (A.D.lift x).val A.D) A.normalized hs.twice y
  change (Nat.card {p : points ho hc (A.D.lift x).val //
    A.D.degree (component A.D p.val) = y} : ℝ)*A.D.half y =
    (Nat.card {p : points ho hc (A.D.lift x).val //
    A.D.degree (component A.D p.val) = s y} : ℝ)*A.D.half (s y) at h
  rw [slice ho hc A.D x y,slice ho hc A.D x (s y)] at h
  rw [FibreData.integralValue,FibreData.integralValue,A.U.measure ho hc,A.U.measure ho hc]
  exact h.symm

theorem counts (x y z : Weight (Fin n)) (h : orbit y z) :
    A.U.integralValue x y = A.U.integralValue x z :=
  all_signed _ (fun s hs ↦ A.single s hs x) h

theorem weyl (x y z : Weight (Fin n)) (h : orbit y z) :
    A.U.satake ho hc A.closed x y = A.U.satake ho hc A.closed x z := by
  rw [FibreData.satake_eq,FibreData.satake_eq,A.counts x y z h]

def chamber : HaarChamber ho hc (Fin n) where
  A := A.D
  U := A.U
  closed := A.closed
  weyl := A.weyl
  matrix := A.matrix

end Based

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- IwasawaDegree
section



/-! # The Iwasawa degree of a point in a compact double coset -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

namespace Iwasawa
variable (I : Iwasawa K n)

abbrev diag (a : Weight (Fin n)) := (I.lift a).val

theorem diag_add (x y : Weight (Fin n)) : I.diag (x+y) = I.diag x * I.diag y := by
  rw [diag,I.add]
  rfl

theorem diag_comm (x y : Weight (Fin n)) : Commute (I.diag x) (I.diag y) := by
  change I.diag x * I.diag y = I.diag y * I.diag x
  rw [← I.diag_add,← I.diag_add,add_comm]

def fixedPart (s : Weight (Fin n) → Weight (Fin n)) : Subgroup G :=
  Subgroup.centralizer {g : G | ∃ a, s a = a ∧ g = I.diag a}

theorem belongs {m : G} :
    m ∈ I.fixedPart s ↔ ∀ a, s a = a → I.diag a * m = m * I.diag a := by
  constructor
  · intro h a ha
    exact h _ ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha

def rep (s : Weight (Fin n) → Weight (Fin n)) (a : Weight (Fin n)) : I.fixedPart s :=
  ⟨I.diag a, I.belongs.mpr fun z _ ↦ (I.diag_comm z a).eq⟩

abbrev localK (s : Weight (Fin n) → Weight (Fin n)) :=
  K.comap (I.fixedPart s).subtype

end Iwasawa

namespace Realization
variable (R : Realization ho hc n)

def height (g : G) := (R.I.chart ho hc).index g

theorem height_right (g : G) (k : K) : R.height (g*k.val) = R.height g := by
  have h : (g : G ⧸ K) = ((g*k.val : G) : G ⧸ K) := QuotientGroup.eq.mpr (by
    rw [inv_mul_cancel_left]
    exact k.property)
  exact congrArg (R.I.chart ho hc).index h.symm

theorem height_parabolic (p : R.I.P) : R.height p.val = R.I.degree p :=
  (R.I.chart ho hc).extension p

theorem height_left (p : R.I.P) (g : G) :
    R.height (p.val*g) = R.I.degree p + R.height g := by
  obtain ⟨b,k,rfl⟩ := R.I.iwasawa g
  rw [← mul_assoc,← Subgroup.coe_mul,R.height_right,R.height_right,
    R.height_parabolic,R.height_parabolic,R.I.mul]

theorem height_lift (a : Weight (Fin n)) (g : G) :
    R.height (R.I.diag a * g) = a + R.height g := by
  rw [height_left,R.I.right]

theorem height_K (k : K) : R.height k.val = 0 := by
  rw [← one_mul k.val,R.height_right]
  exact (R.height_parabolic 1).trans (R.I.integral 1 K.one_mem)

theorem bound_height {g : G} {x : Weight (Fin n)} (h : cell K (R.I.diag x) g) :
    HalfCuts.energy (R.height g) 0 ≤ HalfCuts.energy x 0 := by
  obtain ⟨p,k,rfl⟩ := R.I.iwasawa g
  rw [R.height_right,R.height_parabolic]
  obtain ⟨a,l,e⟩ := R.U.decompose p
  have ha := (cell_right _ _ k).mp h
  rw [e,cell_right] at ha
  exact (R.matrix.bound x (R.I.degree p) a ha).elim
    (fun he ↦ (orbit_energy he).le) le_of_lt
end Realization

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- CocharacterLimit
section


/-! # Conjugation by a cocharacter and the retraction onto its fixed part -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

section
variable {a g h b c : G}

/-- Convergence along positive integral powers of the cocharacter. -/
def contracts (a g b : G) : Prop :=
  Tendsto (fun i : ℕ ↦ MulAut.conj (a^i) g) atTop (𝓝 b)

theorem contracts.mul (hg : contracts a g b) (hh : contracts a h c) :
    contracts a (g*h) (b*c) := by
  unfold contracts at *
  simpa only [map_mul] using hg.mul hh

theorem contracts.inv (hg : contracts a g b) : contracts a g⁻¹ b⁻¹ := by
  unfold contracts at *
  simpa only [map_inv] using hg.inv

theorem contracts.commutes (h : Commute a b) : contracts a b b := by
  have e (i : ℕ) : MulAut.conj (a^i) b = b := by
    change a^i*b*(a^i)⁻¹ = b
    rw [(h.pow_left i).eq,mul_inv_cancel_right]
  unfold contracts
  simp only [e]
  exact tendsto_const_nhds

end

namespace Iwasawa
variable {I : Iwasawa K n}

structure Flow (I : Iwasawa K n) (s : Weight (Fin n) → Weight (Fin n)) where
  slope : Weight (Fin n)
  fixed : s slope = slope
  limit : ∀ p : I.P, ∃ m : I.fixedPart s, contracts (I.diag slope) p.val m.val
  inside : ∀ g, contracts (I.diag slope) g 1 → g ∈ I.P
  integral : ∀ k : K, ∀ b, contracts (I.diag slope) k.val b → b ∈ K

namespace Flow
variable (D : I.Flow s)
abbrev a := I.diag D.slope

theorem constant (m : I.fixedPart s) : contracts D.a m.val m.val :=
  contracts.commutes (I.belongs.mp m.property D.slope D.fixed)

theorem stays (p : I.P) (i : ℕ) : MulAut.conj (D.a^i) p.val ∈ I.P :=
  I.P.mul_mem (I.P.mul_mem (I.P.pow_mem (I.lift D.slope).prop i) p.prop)
    (I.P.inv_mem (I.P.pow_mem (I.lift D.slope).prop i))

variable [T2Space G]

theorem unique {g x y : G} (h : contracts D.a g x) (k : contracts D.a g y) :
    x = y := tendsto_nhds_unique h k

def project : I.P →* I.fixedPart s where
  toFun p := (D.limit p).choose
  map_one' := Subtype.ext (D.unique (D.limit 1).choose_spec (D.constant 1))
  map_mul' x y := Subtype.ext (D.unique (D.limit (x*y)).choose_spec
    ((D.limit x).choose_spec.mul (D.limit y).choose_spec))

theorem projects (p : I.P) : contracts D.a p.val (D.project p).val := (D.limit p).choose_spec

theorem projected_in (p : I.P) : (D.project p).val ∈ I.P :=
  I.closed.mem_of_tendsto (D.projects p) (Eventually.of_forall (D.stays p))

theorem identity (p : I.P) (m : I.fixedPart s) (h : p.val = m.val) : D.project p = m := by
  apply Subtype.ext
  apply D.unique (D.projects p)
  rw [h]
  exact D.constant m

theorem project_diag (x : Weight (Fin n)) : D.project (I.lift x) = I.rep s x :=
  D.identity _ _ rfl

theorem kernel (g : G) : g ∈ unip I.P.subtype D.project ↔ contracts D.a g 1 := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    have h := D.projects p
    rw [MonoidHom.mem_ker.mp hp] at h
    exact h
  · intro h
    let p : I.P := ⟨g,D.inside g h⟩
    exact ⟨p,MonoidHom.mem_ker.mpr (Subtype.ext (D.unique (D.projects p) h)),rfl⟩

end Flow
end Iwasawa

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- LeviProjectionDegree
section


/-! # Recovering the additive central map on a wall Levi -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

namespace Iwasawa

/-- Only the two usual decompositions on the centralizer. -/
structure Decompositions (I : Iwasawa K n) (s : Weight (Fin n) → Weight (Fin n)) : Prop where
  factor : ∀ m : I.fixedPart s, ∃ x, block (I.localK s) (I.rep s x) m
  triangular : ∀ m : I.fixedPart s, ∃ p : I.P, ∃ k : I.localK s, m.val = p.val * k.val.val

end Iwasawa

namespace Realization
variable (R : Realization ho hc n)

def projection (s : Weight (Fin n) → Weight (Fin n)) (m : R.I.fixedPart s) : Weight (Fin n) :=
  R.height m.val + s (R.height m.val)

theorem proj_cell (hs : Basic n s) {x : Weight (Fin n)} {m : R.I.fixedPart s}
    (h : block (R.I.localK s) (R.I.rep s x) m) : R.projection s m = x + s x := by
  apply central_weight hs
  intro a ha
  rw [add_comm (R.height _),← R.height_lift]
  apply R.bound_height
  obtain ⟨k,l,rfl⟩ := h
  refine ⟨⟨_,k.property⟩,⟨_,l.property⟩,?_⟩
  change R.I.diag a * (k.val.val * R.I.diag x * l.val.val) =
    k.val.val * R.I.diag (x+a) * l.val.val
  have hh := R.I.belongs.mp k.val.property a ha
  rw [← mul_assoc,← mul_assoc,hh,mul_assoc k.val.val,R.I.diag_add,(R.I.diag_comm a x).eq]

theorem proj_compact_left (hs : Basic n s) (D : R.I.Decompositions s)
    (k : R.I.localK s) (m : R.I.fixedPart s) :
    R.projection s (k.val*m) = R.projection s m := by
  obtain ⟨y,h⟩ := D.factor m
  rw [R.proj_cell hs h]
  apply R.proj_cell hs
  obtain ⟨b,c,rfl⟩ := h
  exact ⟨k*b,c,by simp only [Subgroup.coe_mul,mul_assoc]⟩

theorem proj_add (hs : Basic n s) (D : R.I.Decompositions s) (m m' : R.I.fixedPart s) :
    R.projection s (m*m') = R.projection s m + R.projection s m' := by
  obtain ⟨p,k,h⟩ := D.triangular m
  have hm : R.projection s m = R.I.degree p + s (R.I.degree p) := by
    unfold projection
    rw [h,R.height_right _ ⟨k.val.val,k.property⟩,R.height_parabolic]
  rw [hm,← R.proj_compact_left hs D k m']
  unfold projection
  change R.height (m.val*m'.val) + s (R.height (m.val*m'.val)) =
    _ + (R.height (k.val.val*m'.val) + s (R.height (k.val.val*m'.val)))
  rw [h,mul_assoc,R.height_left,hs.linear,add_add_add_comm]

theorem proj_K (hs : Basic n s) (m : R.I.localK s) : R.projection s m.val = 0 := by
  unfold projection
  rw [R.height_K ⟨m.val.val,m.property⟩,hs.zero,add_zero]

theorem proj_diag (x : Weight (Fin n)) :
    R.projection s (R.I.rep s x) = x + s x := by
  change R.height (R.I.lift x).val + s (R.height (R.I.lift x).val) = _
  rw [R.height_parabolic,R.I.right]

end Realization

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- LimitRetraction
section



/-! # Compact intersection, Levi Iwasawa decomposition and the projection kernel -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

namespace Iwasawa.Flow
variable [T2Space G] {I : Iwasawa K n} (D : I.Flow s)

theorem conjugate (m : I.fixedPart s) {g : G}
    (h : g ∈ unip I.P.subtype D.project) :
    m.val*g*m.val⁻¹ ∈ unip I.P.subtype D.project := by
  have ht := ((D.constant m).mul ((D.kernel g).mp h)).mul (D.constant m).inv
  rw [mul_one,mul_inv_cancel] at ht
  exact (D.kernel _).mpr ht

theorem levi : Levi I.P.subtype K (I.fixedPart s).subtype D.project where
  section_on p := ⟨⟨_,D.projected_in p⟩,D.identity _ _ rfl,rfl⟩
  stable := by
    intro k
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact D.conjugate k.val hu
    · intro hg
      refine ⟨_,D.conjugate k.val⁻¹ hg,?_⟩
      change k.val.val * (k.val.val⁻¹*g*(k.val.val⁻¹)⁻¹) * k.val.val⁻¹ = g
      group

include D in
theorem triangular (m : I.fixedPart s) :
    ∃ p : I.P, ∃ k : I.localK s, m.val = p.val*k.val.val := by
  obtain ⟨p,k,h⟩ := I.iwasawa m.val
  have hk : contracts D.a k.val ((D.project p)⁻¹*m).val := by
    have ht := (D.projects p).inv.mul (D.constant m)
    have he : p.val⁻¹*m.val = k.val := by rw [h,inv_mul_cancel_left]
    rw [he] at ht
    exact ht
  refine ⟨⟨_,D.projected_in p⟩,⟨(D.project p)⁻¹*m,D.integral k ((D.project p)⁻¹*m).val hk⟩,?_⟩
  change m.val = (D.project p).val * ((D.project p).val⁻¹*m.val)
  rw [mul_inv_cancel_left]

theorem difference (g b : G) (h : contracts D.a g b) (ho : IsOpen (K : Set G)) :
    ∃ i : ℕ, b⁻¹ * MulAut.conj (D.a^i) g ∈ K := by
  have h₀ : Tendsto (fun i : ℕ ↦ b⁻¹ * MulAut.conj (D.a^i) g) atTop (𝓝 (b⁻¹*b)) :=
    tendsto_const_nhds.mul h
  rw [inv_mul_cancel] at h₀
  exact (h₀.eventually (ho.mem_nhds K.one_mem)).exists

theorem degree (R : Realization ho hc n) (D : R.I.Flow s) (p : R.I.P) :
    R.I.degree ⟨_,D.projected_in p⟩ = R.I.degree p := by
  let m : R.I.P := ⟨_,D.projected_in p⟩
  obtain ⟨i,hi⟩ := D.difference _ _ (D.projects p) ho
  let t : R.I.P := R.I.lift D.slope ^ i
  have h : (m⁻¹ * (t*p*t⁻¹)).val ∈ K := hi
  have e := R.I.integral _ h
  rw [R.I.mul,R.lattice.inverse,R.I.mul,R.I.mul,R.lattice.inverse] at e
  change R.I.degree m = _
  have he : R.I.degree t + R.I.degree p + -R.I.degree t = R.I.degree p := by abel
  rw [he] at e
  exact (neg_add_eq_zero.mp e)

end Iwasawa.Flow

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- CartanByRetraction
section


/-! # The rank one data from the Cartan decomposition of the fixed part -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

namespace Iwasawa
structure Reflected (I : Iwasawa K n) (s : Weight (Fin n) → Weight (Fin n)) : Prop where
  factor : ∀ m : I.fixedPart s, ∃ y, block (I.localK s) (I.rep s y) m
  lift : ∃ k : K, ∀ y, k.val * I.diag y * k.val⁻¹ = I.diag (s y)

namespace Reflected
variable {I : Iwasawa K n} (H : I.Reflected s)

include H in
theorem representative : ∃ k : I.localK s,
    ∀ y, k.val * I.rep s y * k.val⁻¹ = I.rep s (s y) := by
  obtain ⟨k,hk⟩ := H.lift
  have hm : k.val ∈ I.fixedPart s := by
    refine I.belongs.mpr fun a ha ↦ ?_
    have he := hk a
    rw [ha] at he
    exact ((mul_inv_eq_iff_eq_mul.mp he)).symm
  exact ⟨⟨⟨k,hm⟩,k.property⟩, fun y ↦ Subtype.ext (hk y)⟩

end Reflected
end Iwasawa

namespace Realization
variable [T2Space G] (R : Realization ho hc n) (hs : Basic n s)
    (D : R.I.Flow s) (C : R.I.Reflected s)

def cartanDegrees (hs : Basic n s) (D : R.I.Flow s) (C : R.I.Reflected s) :
    Cartan (R.I.localK s) (D.project ∘ R.I.lift) s :=
  let h : D.project ∘ R.I.lift = R.I.rep s := funext D.project_diag
  { add := by rw [h]; exact fun x y ↦ Subtype.ext (R.I.diag_add x y)
    factor := by rw [h]; exact C.factor
    representative := by rw [h]; exact C.representative
    central := by
      rw [h]
      exact fun x m ↦ Subtype.ext (R.I.belongs.mp m.property _ (hs.fixed x))
    ν := R.projection s
    linear := R.proj_add hs ⟨C.factor,D.triangular⟩
    integral := R.proj_K hs
    torus := by rw [h]; exact R.proj_diag }

include D in
theorem at_project (p : R.I.P) :
    R.height (D.project p).val = R.I.degree p :=
  (R.height_parabolic ⟨_,D.projected_in p⟩).trans (Iwasawa.Flow.degree R D p)

include D in
theorem radical (p : R.I.P) (h : p ∈ D.project.ker) : R.I.degree p = 0 := by
  rw [← R.at_project D p,MonoidHom.mem_ker.mp h]
  exact R.height_K 1

def rankOne (hs : Basic n s) (D : R.I.Flow s) (C : R.I.Reflected s) :
    RankOne R.I.P.subtype K R.I.degree R.I.lift s where
  M := R.I.fixedPart s
  j := (R.I.fixedPart s).subtype
  f := D.project
  levi := D.levi
  cartan := R.cartanDegrees hs D C
  radical := R.radical D
  determinant p := by
    change R.projection s (D.project p) = _
    rw [projection,R.at_project D]

end Realization

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- StandardWall
section




/-! # Construction of the rank-one projections from matrix data -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open HalfCuts Matrix


/-- Keep the ambient finite order and use the native equality decision of Fin. -/
abbrev coordinateOrder (r : ℕ) : LinearOrder (Fin r) :=
  { (inferInstance : LinearOrder (Fin r)) with
    toDecidableEq := instDecidableEqFin r
    compare_eq_compareOfLessAndEq := by
      rw [show instDecidableEqFin r = (LinearOrder.toDecidableEq : DecidableEq (Fin r)) from
        Subsingleton.elim _ _]
      exact LinearOrder.compare_eq_compareOfLessAndEq }

attribute [local instance 4000] coordinateOrder

namespace Realization

/-- Matrix conventions for the standard minimal parabolic and its split torus. -/
structure Standard (R : Realization ho hc n) : Prop where
  injective : Function.Injective R.matrix.ρ
  continuous : Continuous R.matrix.ρ
  order : Monotone (entries WallSlope.regular ∘ R.matrix.σ)
  parabolic : ∀ g, g ∈ R.I.P ↔ (R.matrix.ρ g).BlockTriangular id
  scalar : ∀ x i j, entries x (R.matrix.σ i) = entries x (R.matrix.σ j) →
    R.matrix.d x i = R.matrix.d x j

namespace Standard
variable {R : Realization ho hc n} (D : R.Standard)
include D

theorem slopes (a : Weight (Fin n)) (h : Monotone (entries a ∘ R.matrix.σ)) :
    Slopes R.matrix.ρ (R.I.diag a) (R.matrix.d a) (entries a ∘ R.matrix.σ) := by
  refine ⟨R.matrix.torus a,?_,D.scalar a,?_,h⟩
  · intro i
    apply norm_pos_iff.mp
    rw [R.matrix.weights]
    exact zpow_pos (zero_lt_one.trans R.matrix.large) _
  intro i j h
  rw [R.matrix.weights,R.matrix.weights]
  exact zpow_lt_zpow_right₀ R.matrix.large h

theorem flow (hs : Basic n s) : Nonempty (R.I.Flow s) := by
  obtain ⟨a,ha,hord,hfixed⟩ := WallSlope.separate R.matrix.σ D.order hs
  have hd := D.slopes a hord
  refine ⟨⟨a,ha,?_,?_,?_⟩⟩
  · intro p
    obtain ⟨x,hx,he⟩ := hd.realize hc D.continuous D.injective R.detect p.val
      ((D.parabolic _).mp p.property) ((D.parabolic _).mp (R.I.P.inv_mem p.property))
    refine ⟨⟨x,R.I.belongs.mpr ?_⟩,hx⟩
    intro b hb
    apply D.injective
    have ht : R.matrix.ρ (R.I.diag b) = diagonal (R.matrix.d b) := R.matrix.torus b
    rw [map_mul,map_mul,ht,he]
    exact keep_commutes (fun i j e ↦ D.scalar b i j (hfixed b hb i j e)) _
  · exact fun g h ↦ (D.parabolic g).mpr (hd.inside D.continuous g h)
  intro k b h
  exact R.detect b
    (diag_integral hd.diagonalize hd.nonzero D.continuous h (R.matrix.units k))
    (diag_integral hd.diagonalize hd.nonzero D.continuous h.inv (R.matrix.units k⁻¹))

def based (D : R.Standard) (C : ∀ s, Basic n s → R.I.Reflected s) : Based ho hc n :=
  { toRealization := R
    simple := by
      intro s hs
      letI := T2Space.of_injective_continuous D.injective D.continuous
      obtain ⟨H⟩ := D.flow hs
      exact ⟨R.rankOne hs H (C s hs)⟩ }

end Standard
end Realization

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- MatrixApartment
section




/-! # Signed cocharacters and valuation coordinates on a minimal parabolic -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
attribute [local instance 4000] coordinateOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000

theorem entries_add {c : ℕ} (x y : Weight (Fin n)) (i : Fin n ⊕ Fin n ⊕ Fin c) :
    entries (x+y) i = entries x i + entries y i := by
  rcases i with i|i|i <;> simp [entries,neg_add,add_comm]

theorem entries_zero {c : ℕ} (i : Fin n ⊕ Fin n ⊕ Fin c) :
    entries (0 : Weight (Fin n)) i = 0 := by
  rcases i with i|i|i <;> simp [entries]

/-- Matrix coordinates, before choosing degrees, a compact factor or a radical. -/
structure Apartment (K : Subgroup G) (n : ℕ) where
  E : Type u
  [field : NormedField E]
  [ultra : IsUltrametricDist E]
  π : E
  q : ℝ
  large : 1 < q
  norm : ‖π‖ = q⁻¹
  residue : ∃ p : ℕ, 0 < p ∧ ‖(p : E)‖ < 1
  N : ℕ
  c : ℕ
  σ : Fin N ≃ Fin n ⊕ Fin n ⊕ Fin c
  order : StrictMono (entries WallSlope.regular ∘ σ)
  ρ : G →* Matrix (Fin N) (Fin N) E
  continuous : Continuous ρ
  injective : Function.Injective ρ
  compact : ∀ g, g ∈ K ↔ integral (ρ g) ∧ integral (ρ (g⁻¹))
  torus : ∀ x : Weight (Fin n), ∃ g, ρ g = diagonal (fun i ↦ π ^ (-entries x (σ i)))
  values : ∀ p : borel ρ, ∃ x : Weight (Fin n),
    ∀ i, ‖ρ p.val i i‖ = q ^ entries x (σ i)

attribute [instance] Apartment.field Apartment.ultra

namespace Apartment
variable (A : Apartment K n)

abbrev coord (x : Weight (Fin n)) (i : Fin A.N) := entries x (A.σ i)
abbrev d (x : Weight (Fin n)) (i : Fin A.N) : A.E := A.π ^ (-A.coord x i)

theorem positive : 0 < A.q := zero_lt_one.trans A.large

theorem nonzero : A.π ≠ 0 := by
  apply norm_pos_iff.mp
  rw [A.norm]
  exact inv_pos.mpr A.positive

theorem weights (x : Weight (Fin n)) (i : Fin A.N) :
    ‖A.d x i‖ = A.q ^ A.coord x i := by
  rw [d,norm_zpow,A.norm,_root_.zpow_neg,_root_.inv_zpow,inv_inv]

def rep (x : Weight (Fin n)) : borel A.ρ :=
  ⟨(A.torus x).choose,by
    change (A.ρ _).BlockTriangular id
    rw [(A.torus x).choose_spec]
    exact blockTriangular_diagonal _⟩

theorem diag (x : Weight (Fin n)) : A.ρ (A.rep x).val = diagonal (A.d x) :=
  (A.torus x).choose_spec

theorem rep_add (x y : Weight (Fin n)) : A.rep (x+y) = A.rep x * A.rep y := by
  apply Subtype.ext
  apply A.injective
  rw [Subgroup.coe_mul,map_mul,A.diag,A.diag,A.diag,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  simp only [d,coord,entries_add,neg_add,zpow_add₀ A.nonzero]

def degree (p : borel A.ρ) : Weight (Fin n) := (A.values p).choose

theorem valuation (p : borel A.ρ) (i : Fin A.N) :
    ‖A.ρ p.val i i‖ = A.q ^ A.coord (A.degree p) i :=
  (A.values p).choose_spec i

theorem unique (p : borel A.ρ) {x : Weight (Fin n)}
    (h : ∀ i, ‖A.ρ p.val i i‖ = A.q ^ A.coord x i) : A.degree p = x := by
  funext j
  let i := A.σ.symm (Sum.inl j)
  have hs : A.σ i = Sum.inl j := A.σ.apply_symm_apply _
  have he : A.coord (A.degree p) i = A.coord x i :=
    (show StrictMono (fun z : ℤ ↦ A.q ^ z) from fun _ _ ↦ zpow_lt_zpow_right₀ A.large).injective
      ((A.valuation p i).symm.trans (h i))
  simpa only [coord,hs,entries,Sum.elim_inl] using he

theorem mul (p q : borel A.ρ) : A.degree (p*q) = A.degree p + A.degree q := by
  apply A.unique
  intro i
  rw [mul_diag,norm_mul,A.valuation,A.valuation]
  simp only [coord,entries_add,zpow_add₀ A.positive.ne']

theorem right (x : Weight (Fin n)) : A.degree (A.rep x) = x := by
  apply A.unique
  intro i
  rw [A.diag,diagonal_apply_eq,A.weights]

theorem compact_degree (p : borel A.ρ) (hp : p.val ∈ K) : A.degree p = 0 := by
  obtain ⟨h,h'⟩ := (A.compact p.val).mp hp
  apply A.unique
  intro i
  rw [coord,entries_zero,zpow_zero]
  refine le_antisymm (h i i) ?_
  have hi := congrArg (fun z : A.E ↦ ‖z‖) (inverse_diag A.ρ p i)
  simp only [norm_mul,norm_one] at hi
  exact hi.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) (h' i i))

def decomposes : Prop :=
  ∀ g : G, ∃ k : K, (A.ρ (g*k.val)).BlockTriangular id

def chart (h : A.decomposes) : Iwasawa K n where
  P := borel A.ρ
  closed := closed A.ρ A.continuous
  degree := A.degree
  mul := A.mul
  integral := A.compact_degree
  iwasawa := by
    intro g
    obtain ⟨k,hk⟩ := h g
    exact ⟨⟨_,hk⟩,k⁻¹,(mul_inv_cancel_right _ _).symm⟩
  lift := A.rep
  right := A.right
  add := A.rep_add

end Apartment

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ApartmentRadical
section



/-! # Extracting the compact torus and the unipotent radical by contraction -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
attribute [local instance 4000] coordinateOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000

namespace Apartment
variable (A : Apartment K n)

theorem norm_bound {a : Fin A.N → A.E} (h : ∀ i, ‖a i‖ = 1) :
    integral (diagonal a) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact (h _).le
  simp

theorem diag_compact {k : G} {a : Fin A.N → A.E} (hk : A.ρ k = diagonal a)
    (h : ∀ i, ‖a i‖ = 1) : k ∈ K := by
  apply (A.compact k).mpr
  rw [hk]
  refine ⟨A.norm_bound h,fun i j ↦ ?_⟩
  have hs : diagonal a * A.ρ (k⁻¹) = 1 := by rw [← hk,← map_mul,mul_inv_cancel,map_one]
  have he := congrArg (fun b ↦ ‖b i j‖) hs
  simp only [diagonal_mul,norm_mul,h,one_mul,one_apply] at he
  rw [he]
  split <;> simp

theorem slopes (a : Weight (Fin n)) (h : Monotone (A.coord a)) :
    Slopes A.ρ (A.rep a).val (A.d a) (A.coord a) := by
  refine ⟨A.diag a,fun i ↦ zpow_ne_zero _ A.nonzero,?_,?_,h⟩
  · intro i j e
    rw [d,d,e]
  intro i j e
  rw [A.weights,A.weights]
  exact zpow_lt_zpow_right₀ A.large e

include hc in
theorem diagonal_part (p : borel A.ρ) :
    ∃ b : borel A.ρ, A.ρ b.val = diagonal (fun i ↦ A.ρ p.val i i) := by
  have h := A.slopes WallSlope.regular A.order.monotone
  obtain ⟨g,_,hg⟩ := h.realize hc A.continuous A.injective
    (fun g b c ↦ (A.compact g).mpr ⟨b,c⟩) p.val (upper _ p) (upper _ p⁻¹)
  have he : A.ρ g = diagonal (fun i ↦ A.ρ p.val i i) := by
    rw [hg]
    ext i j
    rw [keep,of_apply,diagonal_apply]
    have hi : Function.Injective (A.coord WallSlope.regular) := A.order.injective
    simp only [hi.eq_iff]
    split
    · subst j; rfl
    rfl
  refine ⟨⟨g,?_⟩,he⟩
  change (A.ρ g).BlockTriangular id
  rw [he]
  exact blockTriangular_diagonal _

include hc in
theorem factor_zero (p : borel A.ρ) (hp : A.degree p = 0) :
    ∃ a : strict A.ρ, ∃ k : K, p.val = a.val*k.val := by
  obtain ⟨k,hk⟩ := A.diagonal_part (hc:=hc) p
  have hin : k.val ∈ K := by
    apply A.diag_compact hk
    intro i
    rw [A.valuation,hp,coord,entries_zero,zpow_zero]
  have h : (p*k⁻¹).val ∈ strict A.ρ :=
    UpperImage.cancel A.ρ p k (fun i ↦ by rw [hk,diagonal_apply_eq])
  exact ⟨⟨_,h⟩,⟨_,hin⟩,(inv_mul_cancel_right p.val k.val).symm⟩

def fibres (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (h : A.decomposes) :
    FibreData ((A.chart h).chart ho hc) where
  N := strict A.ρ
  in_kernel := by
    intro a
    let p : borel A.ρ := ⟨a.val,a.property.1⟩
    refine ⟨p,rfl,A.unique p ?_⟩
    intro i
    change ‖A.ρ a.val i i‖ = _
    rw [a.property.2,norm_one,coord,entries_zero,zpow_zero]
  decompose := by
    intro (p : borel A.ρ)
    let t := A.rep (A.degree p)
    have ht : A.degree t = A.degree p := A.right _
    have he : A.degree (t⁻¹*p) = 0 := by
      apply add_left_cancel (a:=A.degree t)
      rw [← A.mul,mul_inv_cancel_left,add_zero,ht]
    obtain ⟨a,k,hk⟩ := A.factor_zero (hc:=hc) _ he
    refine ⟨a,k,?_⟩
    change p.val = t.val*a.val*k.val
    rw [mul_assoc,← hk,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left]

def realization (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (h : A.decomposes) :
    Realization ho hc n where
  I := A.chart h
  U := A.fibres ho hc h
  closed := strict_closed _ A.continuous
  matrix :=
    { E := A.E
      π := A.π
      q := A.q
      large := A.large
      uniformizer := A.norm
      N := A.N
      c := A.c
      σ := A.σ
      ρ := A.ρ
      d := A.d
      units := fun k ↦ ((A.compact k.val).mp k.property).1
      torus := A.diag
      weights := A.weights
      radical := fun a ↦ ⟨a.property.1,a.property.2⟩ }
  residue := A.residue
  detect := fun g b c ↦ (A.compact g).mpr ⟨b,c⟩

theorem standard (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (h : A.decomposes) :
    (A.realization ho hc h).Standard where
  injective := A.injective
  continuous := A.continuous
  order := A.order.monotone
  parabolic _ := Iff.rfl
  scalar _ _ _ e := congrArg (fun m : ℤ ↦ A.π ^ (-m)) e

end Apartment

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WallBlocks
section


/-! # The Cartan decomposition on the blocks and the simple reflections -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
attribute [local instance 4000] coordinateOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000

section
variable {N c : ℕ} {E : Type u} [NormedField E]

def preserves (σ : Fin N ≃ Fin n ⊕ Fin n ⊕ Fin c)
    (s : Weight (Fin n) → Weight (Fin n)) (B : Matrix (Fin N) (Fin N) E) : Prop :=
  ∀ i j, B i j ≠ 0 → ∀ x, s x = x → entries x (σ i) = entries x (σ j)

def wallCartan (K : Subgroup G) (σ : Fin N ≃ Fin n ⊕ Fin n ⊕ Fin c)
    (ρ : G →* Matrix (Fin N) (Fin N) E) (π : E) : Prop :=
  ∀ s, Basic n s → ∀ g, preserves σ s (ρ g) →
  ∃ (y : Weight (Fin n)) (k l : K), preserves σ s (ρ k.val) ∧ preserves σ s (ρ l.val) ∧
    ρ g = ρ k.val * diagonal (fun i ↦ π ^ (-entries y (σ i))) * ρ l.val

def representWeyl (K : Subgroup G) (σ : Fin N ≃ Fin n ⊕ Fin n ⊕ Fin c)
    (ρ : G →* Matrix (Fin N) (Fin N) E) (π : E) : Prop :=
  ∀ s, Basic n s → ∃ k : K, ∀ x,
    ρ k.val * diagonal (fun i ↦ π ^ (-entries x (σ i))) =
      diagonal (fun i ↦ π ^ (-entries (s x) (σ i))) * ρ k.val

end

namespace Apartment
variable (A : Apartment K n) (h : A.decomposes)

theorem centralizes (h : A.decomposes) (s : Weight (Fin n) → Weight (Fin n)) (g : G) :
    g ∈ (A.chart h).fixedPart s ↔ preserves A.σ s (A.ρ g) := by
  rw [Iwasawa.belongs]
  change (∀ x, s x = x → (A.rep x).val * g = g * (A.rep x).val) ↔ _
  constructor
  · intro hc i j hij x hx
    have e := congrArg (fun g ↦ A.ρ g i j) (hc x hx)
    simp only [map_mul,A.diag,diagonal_mul,mul_diagonal] at e
    have hd : A.d x i = A.d x j := mul_right_cancel₀ hij (e.trans (mul_comm _ _))
    have he := congrArg (fun t : A.E ↦ ‖t‖) hd
    simp only [A.weights] at he
    exact (show StrictMono (fun z : ℤ ↦ A.q ^ z) from fun _ _ ↦ zpow_lt_zpow_right₀ A.large).injective he
  intro hp x hx
  apply A.injective
  rw [map_mul,map_mul,A.diag]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases he : A.ρ g i j = 0
  · rw [he,mul_zero,zero_mul]
  have hd : A.d x i = A.d x j :=
    congrArg (fun z : ℤ ↦ A.π ^ (-z)) (hp i j he x hx)
  rw [hd,mul_comm]

theorem reflected (h : A.decomposes) (C : wallCartan K A.σ A.ρ A.π)
    (W : representWeyl K A.σ A.ρ A.π) (s) (hs : Basic n s) : (A.chart h).Reflected s where
  factor m := by
    obtain ⟨y,k,l,hk,hl,he⟩ := C s hs m.val ((A.centralizes h s _).mp m.property)
    let u : (A.chart h).localK s := ⟨⟨k.val,(A.centralizes h s _).mpr hk⟩,k.property⟩
    let v : (A.chart h).localK s := ⟨⟨l.val,(A.centralizes h s _).mpr hl⟩,l.property⟩
    refine ⟨y,u,v,Subtype.ext (A.injective ?_)⟩
    change A.ρ m.val = A.ρ (k.val*(A.rep y).val*l.val)
    rw [map_mul,map_mul,A.diag]
    exact he
  lift := by
    obtain ⟨k,hk⟩ := W s hs
    refine ⟨k,fun y ↦ mul_inv_eq_iff_eq_mul.mpr (A.injective ?_)⟩
    change A.ρ (k.val*(A.rep y).val) = A.ρ ((A.rep (s y)).val*k.val)
    rw [map_mul,map_mul,A.diag,A.diag]
    exact hk y

def based (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (h : A.decomposes) (C : wallCartan K A.σ A.ρ A.π) (W : representWeyl K A.σ A.ρ A.π) :
    Based ho hc n := (A.standard ho hc h).based (A.reflected h C W)

end Apartment

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- HyperbolicApartment
section



/-! # The hyperbolic unitary group in a faithful matrix representation -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
attribute [local instance 4000] coordinateOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}

variable {E : Type u} [NormedField E] (σ : Fin N ≃ Slots n c) (τ : E ≃+* E)

def adj (B : Matrix (Fin N) (Fin N) E) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i j ↦ τ (B (opposite σ j) (opposite σ i))

/-- A chosen integral basis with hyperbolic pairs. In odd dimension there is one
extra vector of norm one. The index order determines the minimal parabolic. -/
structure Model (K : Subgroup G) (n : ℕ) where
  E : Type u
  [field : NormedField E]
  [ultra : IsUltrametricDist E]
  π : E
  q : ℝ
  large : 1 < q
  norm : ‖π‖ = q⁻¹
  residue : ∃ p : ℕ, 0 < p ∧ ‖(p : E)‖ < 1
  discrete : ∀ a : E, a ≠ 0 → ∃ m : ℤ, ‖a‖ = q ^ m
  star : E ≃+* E
  fixed : star π = π
  isometric : ∀ a, ‖star a‖ = ‖a‖
  N : ℕ
  c : ℕ
  σ : Fin N ≃ Slots n c
  order : StrictMono (entries WallSlope.regular ∘ σ)
  ρ : G →* Matrix (Fin N) (Fin N) E
  continuous : Continuous ρ
  injective : Function.Injective ρ
  full : ∀ B, (∃ g, ρ g = B) ↔ adj σ star B * B = 1
  compact : ∀ g, g ∈ K ↔ integral (ρ g) ∧ integral (ρ (g⁻¹))

attribute [instance] Model.field Model.ultra

namespace Model
variable (M : Model K n)

theorem inverse (g : G) : M.ρ (g⁻¹) = adj M.σ M.star (M.ρ g) := by
  have h := (M.full _).mp ⟨g,rfl⟩
  have hi : M.ρ g * M.ρ (g⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  exact (left_inv_eq_right_inv h hi).symm

theorem nonzero : M.π ≠ 0 := by
  apply norm_pos_iff.mp
  rw [M.norm]
  exact inv_pos.mpr (zero_lt_one.trans M.large)

theorem torus (x : Weight (Fin n)) :
    ∃ g, M.ρ g = diagonal (fun i ↦ M.π ^ (-entries x (M.σ i))) := by
  apply (M.full _).mpr
  ext i j
  rw [mul_diagonal,adj,of_apply,diagonal_apply,one_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,opposite_entries,neg_neg,map_zpow₀,M.fixed]
    rw [← zpow_add₀ M.nonzero,add_neg_cancel,zpow_zero]
  have e : opposite M.σ j ≠ opposite M.σ i := (opposite_twice _).injective.ne (Ne.symm h)
  rw [if_neg h,if_neg e,map_zero,zero_mul]

theorem pair_norm (p : borel M.ρ) (i : Fin M.N) :
    ‖M.ρ p.val (opposite M.σ i) (opposite M.σ i)‖ = ‖M.ρ p.val i i‖⁻¹ := by
  have h := inverse_diag M.ρ p i
  rw [Subgroup.coe_inv,M.inverse,adj,of_apply] at h
  have ht := congrArg (fun z : M.E ↦ ‖z‖) h
  simp only [norm_mul,M.isometric,norm_one] at ht
  have hn := left_ne_zero_of_mul_eq_one ht
  exact mul_left_cancel₀ hn (ht.trans (mul_inv_cancel₀ hn).symm)

theorem values (p : borel M.ρ) :
    ∃ x : Weight (Fin n), ∀ i, ‖M.ρ p.val i i‖ = M.q ^ entries x (M.σ i) := by
  have hex (j : Fin n) : ∃ m : ℤ, let i := M.σ.symm (Sum.inl j)
      ‖M.ρ p.val i i‖ = M.q^m := by
    apply M.discrete
    exact left_ne_zero_of_mul_eq_one (inverse_diag M.ρ p _)
  choose x hx using hex
  refine ⟨x,?_⟩
  intro i
  obtain ⟨z,rfl⟩ := M.σ.symm.surjective i
  rw [M.σ.apply_symm_apply]
  rcases z with j|j|j
  · exact hx j
  · have h := M.pair_norm p (M.σ.symm (Sum.inl j))
    rw [show opposite M.σ (M.σ.symm (Sum.inl j)) = M.σ.symm (Sum.inr (Sum.inl j))
      by rw [opposite,M.σ.apply_symm_apply];rfl,hx] at h
    simpa only [entries,Sum.elim_inr,Sum.elim_inl,_root_.zpow_neg] using h
  · let i := M.σ.symm (Sum.inr (Sum.inr j))
    have h := M.pair_norm p i
    have he : opposite M.σ i = i := by unfold i; rw [opposite,M.σ.apply_symm_apply];rfl
    rw [he] at h
    have hn : 0 < ‖M.ρ p.val i i‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one (inverse_diag M.ρ p i))
    change ‖M.ρ p.val i i‖ = M.q^(0:ℤ)
    rw [zpow_zero]
    rcases lt_trichotomy ‖M.ρ p.val i i‖ 1 with h'|h'|h'
    · exact False.elim ((h'.trans (one_lt_inv₀ hn |>.mpr h')).ne h)
    · exact h'
    exact False.elim (((inv_lt_one_of_one_lt₀ h').trans h').ne h.symm)

def apartment : Apartment K n where
  E := M.E
  π := M.π
  q := M.q
  large := M.large
  norm := M.norm
  residue := M.residue
  N := M.N
  c := M.c
  σ := M.σ
  order := M.order
  ρ := M.ρ
  continuous := M.continuous
  injective := M.injective
  compact := M.compact
  torus := M.torus
  values := M.values
end Model

end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WittRepresentatives
section


/-! # Integral representatives of all simple Weyl elements -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
attribute [local instance 4000] coordinateOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}

variable {E : Type u} [NormedField E]

def perm (p : Fin N → Fin N) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i j ↦ if p i = j then 1 else 0

theorem perm_unit (p : Fin N → Fin N) (hp : Function.Involutive p) :
    perm (E:=E) p * perm p = 1 := by
  ext i j
  rw [mul_apply,Finset.sum_eq_single (p i)]
  · simp only [perm,of_apply,if_true,one_mul,hp i,one_apply]
  · intro k _ hk
    simp only [perm,of_apply,if_neg hk.symm,zero_mul]
  simp

theorem perm_integral (p : Fin N → Fin N) : integral (perm (E:=E) p) := by
  intro i j
  rw [perm,of_apply]
  split <;> simp

theorem perm_dual (σ : Fin N ≃ Slots n c) (τ : E ≃+* E)
    (p : Fin N → Fin N) (hp : Function.Involutive p)
    (h : ∀ i, p (opposite σ i) = opposite σ (p i)) :
    adj σ τ (perm p) = perm p := by
  ext i j
  rw [adj,of_apply,perm,of_apply,of_apply,h]
  have he : opposite σ (p j) = opposite σ i ↔ p i = j := by
    rw [(opposite_twice σ).injective.eq_iff]
    exact ⟨fun e ↦ (congrArg p e.symm).trans (hp j),
      fun e ↦ (congrArg p e.symm).trans (hp i)⟩
  simp only [he,apply_ite τ,map_zero,map_one]

namespace Model
variable (M : Model K n)

theorem weyl : representWeyl K M.σ M.ρ M.π := by
  intro s hs
  obtain ⟨p,hp,ho,hx⟩ := realize_permutation M.σ hs
  have ha := perm_dual M.σ M.star p hp ho
  obtain ⟨g,hg⟩ := (M.full (perm p)).mpr (by rw [ha,perm_unit p hp])
  have hk : g ∈ K := by
    rw [M.compact,M.inverse,hg,ha]
    exact ⟨perm_integral _,perm_integral _⟩
  refine ⟨⟨g,hk⟩,fun x ↦ ?_⟩
  ext i j
  simp only [hg,mul_diagonal,diagonal_mul,perm,of_apply]
  split
  · subst j
    rw [one_mul,mul_one,hx]
  rw [zero_mul,mul_zero]

/-- Only the two standard decompositions. -/
structure Decompositions (M : Model K n) : Prop where
  iwasawa : ∀ g, ∃ k : K, (M.ρ (g*k.val)).BlockTriangular id
  cartan : wallCartan K M.σ M.ρ M.π

def based (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (H : M.Decompositions) :
    Based ho hc n :=
  M.apartment.based ho hc H.iwasawa H.cartan M.weyl

end Model

end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- IsotropicCompletion
section


/-! # Completing a normalized isotropic row without division by two -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder

namespace Pivot
variable {E : Type u} [NormedField E] (σ : Fin N ≃ Slots n c) (τ : E ≃+* E)
local notation "w" => opposite σ

def dot (x y : Fin N → E) : E := ∑ j, x j * τ (y (w j))

def e (i : Fin N) : Fin N → E := fun j ↦ if i = j then 1 else 0

theorem entry (A : Matrix (Fin N) (Fin N) E) (i j : Fin N) :
    (A * adj σ τ A) i j = dot σ τ (A i) (A (w j)) := by
  simp only [mul_apply,adj,of_apply,dot]

theorem left (i : Fin N) (x : Fin N → E) : dot σ τ (e i) x = τ (x (w i)) := by
  simp [dot,e]

theorem right (x : Fin N → E) (j : Fin N) : dot σ τ x (e j) = x (w j) := by
  have h (i) : j = w i ↔ w j = i := by
    rw [← (opposite_twice σ).injective.eq_iff,(opposite_twice σ) i]
  simp [dot,e,h,apply_ite τ]

def shifted (a i : Fin N) (r : E) : Fin N → E := fun j ↦ e i j - r * e a j

theorem shift_left (a i : Fin N) (r : E) (x : Fin N → E) :
    dot σ τ (shifted a i r) x = τ (x (w i)) - r * τ (x (w a)) := by
  rw [← left,← left]
  simp only [dot,shifted,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem shift_right (x : Fin N → E) (a j : Fin N) (r : E) :
    dot σ τ x (shifted a j r) = x (w j) - τ r * x (w a) := by
  conv_rhs => rw [← right σ τ x j,← right σ τ x a]
  simp only [dot,shifted,map_sub,map_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

variable (b : Fin N) (v : Fin N → E)

def coeff (i : Fin N) := if i = w b then 0 else τ (v (w i))

def completion : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i ↦ if i = b then v else shifted (w b) i (coeff σ τ b v i)

theorem main_row : completion σ τ b v b = v := by
  change (if b = b then v else shifted (w b) b (coeff σ τ b v b)) = v
  rw [if_pos rfl]

theorem other_row {i : Fin N} (hi : i ≠ b) :
    completion σ τ b v i = shifted (w b) i (coeff σ τ b v i) := by
  change (if i = b then v else shifted (w b) i (coeff σ τ b v i)) = _
  rw [if_neg hi]

theorem main_col (hv : v b = 1) (hb : w b ≠ b) (i : Fin N) :
    completion σ τ b v i b = (1 : Matrix (Fin N) (Fin N) E) i b := by
  by_cases hi : i = b
  · subst i
    rw [main_row,hv,one_apply_eq]
  rw [other_row σ τ b v hi,shifted,e,e,one_apply,if_neg hb,mul_zero,sub_zero]

theorem dot_other {i j : Fin N} (hi : i ≠ b) (hj : j ≠ b) (hb : w b ≠ b) :
    dot σ τ (completion σ τ b v i) (completion σ τ b v j) = e i (w j) := by
  have he (k : Fin N) (hk : k ≠ b) : w b ≠ w k := (opposite_twice σ).injective.ne hk.symm
  rw [other_row σ τ b v hi,other_row σ τ b v hj,shift_left σ τ,
    (opposite_twice σ) b]
  simp only [shifted,e,he i hi,hj,hb,ite_false,mul_zero,sub_zero,map_zero,apply_ite τ,map_one]
  simp only [show (j = w i) ↔ (i = w j) from
    ⟨fun h ↦ by rw [h,opposite_twice σ _],fun h ↦ by rw [h,opposite_twice σ _]⟩]

theorem dot_main (hv : v b = 1) (ht : ∀ i, τ (τ (v i)) = v i)
    (hz : dot σ τ v v = 0) (hb : w b ≠ b) (i j : Fin N) :
    dot σ τ (completion σ τ b v i) (completion σ τ b v j) = e i (w j) := by
  by_cases hi : i = b
  · subst i
    rw [main_row]
    by_cases hj : j = b
    · subst j
      rw [main_row,hz,e,if_neg hb.symm]
    rw [other_row σ τ b v hj,shift_right σ τ,opposite_twice σ b,hv,mul_one,coeff]
    by_cases he : j = w b
    · rw [if_pos he,map_zero,sub_zero,he,opposite_twice σ b,hv,e,if_pos rfl]
    have h : b ≠ w j := fun h ↦ he ((congrArg w h).trans (opposite_twice σ j)).symm
    rw [if_neg he,ht,sub_self,e,if_neg h]
  by_cases hj : j = b
  · subst j
    rw [main_row,other_row σ τ b v hi,shift_left σ τ,opposite_twice σ b,hv,map_one,mul_one,coeff]
    by_cases he : i = w b
    · rw [if_pos he,he,opposite_twice σ b,hv,map_one,sub_zero,e,if_pos rfl]
    rw [if_neg he,sub_self,e,if_neg he]
  exact dot_other σ τ b v hi hj hb

theorem unitary (hv : v b = 1) (ht : ∀ i, τ (τ (v i)) = v i)
    (hz : dot σ τ v v = 0) (hb : w b ≠ b) :
    completion σ τ b v * adj σ τ (completion σ τ b v) = 1 := by
  ext i j
  rw [entry,dot_main σ τ b v hv ht hz hb,opposite_twice σ j,e,one_apply]

end Pivot
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UnitaryBlocks
section


/-! # Coordinate blocks and transformations supported on a stable set -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

theorem anti : StrictAnti (opposite M.σ) := by
  intro i j h
  apply M.order.lt_iff_lt.mp
  simp only [Function.comp_apply, opposite_entries,neg_lt_neg_iff]
  exact M.order h

theorem unique_fixed {i j : I} (hi : w i = i) (hj : w j = j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have h' := M.anti h
    rw [hi,hj] at h'
    exact False.elim (h.asymm h')
  · exact h
  have h' := M.anti h
  rw [hi,hj] at h'
  exact False.elim (h.asymm h')

theorem inv_entry (g : G) (i j : I) : A (g⁻¹) i j = M.star (A g (w j) (w i)) := by
  rw [M.inverse,adj,of_apply]

theorem star_twice (g : G) (i j : I) :
    M.star (M.star (A g i j)) = A g i j := by
  have h := M.inv_entry (g⁻¹) i j
  rw [inv_inv,M.inv_entry,opposite_twice M.σ i,opposite_twice M.σ j] at h
  exact h.symm

theorem row_dot (g : G) (i j : I) :
    Pivot.dot M.σ M.star (A g i) (A g j) = Pivot.e i (w j) := by
  have h : A g * adj M.σ M.star (A g) = 1 := by
    rw [← M.inverse,← map_mul,mul_inv_cancel,map_one]
  have r := congrArg (fun B : Matrix I I M.E ↦ B i (w j)) h
  dsimp only at r
  rw [Pivot.entry,opposite_twice M.σ j,one_apply] at r
  exact r

theorem row_ne (g : G) (i : I) : ∃ j, A g i j ≠ 0 := by
  by_contra! hn
  have h := M.row_dot g i (w i)
  simp [Pivot.dot,Pivot.e,hn,opposite_twice M.σ i] at h

theorem compact_iff (g : G) : g ∈ K ↔ integral (A g) := by
  rw [M.compact]
  refine ⟨And.left, fun h ↦ ⟨h,?_⟩⟩
  intro i j
  rw [M.inv_entry,M.isometric]
  exact h _ _

def blocks (s : Weight (Fin n) → Weight (Fin n)) (g : G) := preserves M.σ s (A g)

theorem blocks_one (s : Weight (Fin n) → Weight (Fin n)) : M.blocks s 1 := by
  intro i j hij x _
  by_contra h
  exact hij (by rw [map_one,one_apply,if_neg (fun e ↦ h (by rw [e]))])

theorem blocks_inv {g : G} (h : M.blocks s g) : M.blocks s g⁻¹ := by
  intro i j hij x hx
  rw [M.inv_entry,map_ne_zero_iff _ M.star.injective] at hij
  have e := h _ _ hij x hx
  rw [opposite_entries,opposite_entries,neg_inj] at e
  exact e.symm

theorem blocks_mul {g f : G} (hg : M.blocks s g) (hf : M.blocks s f) : M.blocks s (g*f) := by
  intro i j hij x hx
  by_contra h
  apply hij
  rw [map_mul,mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_contra ne
  exact h ((hg i a (left_ne_zero_of_mul ne) x hx).trans
    (hf a j (right_ne_zero_of_mul ne) x hx))

/-- The change of coordinates is the identity on rows outside the selected indices. -/
def confined (P : I → Prop) (g : G) : Prop :=
  ∀ i, ¬P i → ∀ j, A g i j = (1 : Matrix I I M.E) i j

variable {M}
variable {P : Fin M.N → Prop} {g f : G}

theorem confined.row (h : M.confined P g) (f : G) {i : I} (hi : ¬P i) (j : I) :
    A (g*f) i j = A f i j := by
  rw [map_mul,mul_apply]
  simp only [h i hi]
  rw [← mul_apply,one_mul]

theorem confined.inv (h : M.confined P g) : M.confined P g⁻¹ := by
  intro i hi j
  have e := h.row (g⁻¹) hi j
  rw [mul_inv_cancel,map_one] at e
  exact e.symm

theorem confined.col (h : M.confined P g) (hp : ∀ i, P (w i) ↔ P i)
    {j : I} (hj : ¬P j) (i : I) : A g i j = (1 : Matrix I I M.E) i j := by
  have e := h.inv (w j) (mt (hp j).mp hj) (w i)
  rw [M.inv_entry,opposite_twice M.σ i,opposite_twice M.σ j,one_apply] at e
  apply M.star.injective
  rw [e,one_apply]
  simp only [apply_ite M.star,map_one,map_zero,(opposite_twice M.σ).injective.eq_iff,eq_comm]

theorem confined.right (h : M.confined P g) (hp : ∀ i, P (w i) ↔ P i)
    (f : G) {j : I} (hj : ¬P j) (i : I) : A (f*g) i j = A f i j := by
  rw [map_mul,mul_apply]
  simp only [fun a ↦ h.col hp hj a]
  rw [← mul_apply,mul_one]

theorem confined.mul (hg : M.confined P g) (hf : M.confined P f) : M.confined P (g*f) := by
  intro i hi j
  rw [hg.row _ hi _,hf _ hi _]

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- PairedColumns
section


/-! # Isolated rows and their paired columns -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

def lone (g : G) (i : I) : Prop := ∀ j, j ≠ i → A g i j = 0

variable {M}
variable {g f : G} {i j : Fin M.N} {P : Fin M.N → Prop}

theorem lone.mul (h : M.lone g i) (f : G) (j : I) :
    A (g*f) i j = A g i i * A f i j := by
  rw [map_mul,mul_apply,Finset.sum_eq_single i]
  · intro k _ hk
    rw [h k hk,zero_mul]
  simp

theorem lone.norm_pair (h : M.lone g i) :
    ‖A g i i‖ * ‖A g (w i) (w i)‖ = 1 := by
  have he := h.mul g⁻¹ i
  rw [mul_inv_cancel,map_one,one_apply_eq,M.inv_entry] at he
  simpa only [norm_mul,M.isometric,norm_one] using congrArg (fun x : M.E ↦ ‖x‖) he.symm

theorem lone.nonzero (h : M.lone g i) : A g i i ≠ 0 :=
  norm_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one h.norm_pair)

theorem lone.inv (h : M.lone g i) : M.lone g⁻¹ i := by
  intro k hk
  have e := h.mul g⁻¹ k
  rw [mul_inv_cancel,map_one,one_apply,if_neg hk.symm] at e
  exact (mul_eq_zero.mp e.symm).resolve_left h.nonzero

theorem lone.column (h : M.lone g i) {j : I} (hj : j ≠ w i) : A g j (w i) = 0 := by
  have ne : w j ≠ i := fun he ↦ hj ((opposite_twice M.σ j).symm.trans (congrArg w he))
  have e := h.inv (w j) ne
  rw [M.inv_entry,opposite_twice M.σ j] at e
  exact M.star.injective (e.trans (map_zero M.star).symm)

theorem lone.right (h : M.lone g i) (hf : M.confined P f) (hi : ¬P i) :
    M.lone (g*f) i := by
  intro k hk
  rw [h.mul,hf i hi k,one_apply,if_neg hk.symm,mul_zero]

theorem lone.left (h : M.lone g i) (hf : M.confined P f) (hi : ¬P i) :
    M.lone (f*g) i := by
  intro k hk
  rw [hf.row g hi k,h k hk]

theorem lone.of_column (h : ∀ k, k ≠ w i → A g k (w i) = 0) : M.lone g i := by
  have r : M.lone g⁻¹ i := by
    intro k hk
    rw [M.inv_entry,h _ ((opposite_twice M.σ).injective.ne hk),map_zero]
  simpa only [inv_inv] using r.inv

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end
