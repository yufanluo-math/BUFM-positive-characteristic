import CoreBatch00582
import CoreBatch00598


-- UnipotentProbability
section



/-! # Invariant probability on the upper unipotent quotient

The fixed means for step d+1 are compact, stable under averaging, and
translation by step d acts on them through commuting transformations.
The identity group starts the descending induction.
-/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix InvariantMeans MeasureTheory
universe u
set_option maxHeartbeats 2500000

namespace PeriodData
variable {A G : Type u} [Group A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G] [ContinuousMul A] [ContinuousMul G]
  (D : PeriodData A G)

def test (x : D.U) : C(D.Domain, ℝ) → C(D.Domain, ℝ) :=
  pull ⟨D.shift x.val x.property, D.shift_continuous x.val x.property⟩

theorem test_mul (x y : D.U) (f : C(D.Domain, ℝ)) :
    D.test x (D.test y f) = D.test ⟨x.val*y.val,D.mul x.property y.property⟩ f := by
  ext z
  induction z using Quot.inductionOn with
  | _ z =>
    change f (D.proj ⟨z.val*x.val*y.val,_⟩) = f (D.proj ⟨z.val*(x.val*y.val),_⟩)
    exact congrArg (f ∘ D.proj) (Subtype.ext (mul_assoc _ _ _))

theorem test_one (h : 1 ∈ D.U) (f : C(D.Domain, ℝ)) :
    D.test ⟨1,h⟩ f = f := by
  ext z
  induction z using Quot.inductionOn with
  | _ z =>
    change f (D.proj ⟨z.val*1,_⟩) = f (D.proj z)
    exact congrArg (f ∘ D.proj) (Subtype.ext (mul_one _))

theorem test_comm {m : C(D.Domain, ℝ) → ℝ} {a b c : D.U}
    (he : c.val * (b.val * a.val) = a.val * b.val) (hc : m ∘ D.test c = m) :
    (m ∘ D.test a) ∘ D.test b = (m ∘ D.test b) ∘ D.test a := by
  let v : D.U := ⟨b.val*a.val,D.mul b.property a.property⟩
  ext f
  change m (D.test a (D.test b f)) = m (D.test b (D.test a f))
  rw [D.test_mul,D.test_mul]
  refine Eq.trans ?_ (congrFun hc (D.test v f))
  change _ = m (D.test c (D.test v f))
  rw [D.test_mul]
  exact congrArg (fun x ↦ m (D.test x f)) (Subtype.ext he.symm)

theorem mean_measure [CompactSpace D.Domain] [T2Space D.Domain]
    {m : C(D.Domain, ℝ) → ℝ} (h : m ∈ means D.Domain) (hi : ∀ x, m ∘ D.test x = m) :
    ∃ μ : Measure D.Domain, IsProbabilityMeasure μ ∧ μ.Regular ∧ D.Invariant μ := by
  refine ⟨realize m h,probability m h,regular m h,⟨fun b hb ↦ ?_⟩⟩
  exact preserved m h ⟨D.shift b hb,D.shift_continuous b hb⟩ (hi ⟨b,hb⟩)

end PeriodData

variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
namespace SplitPhase
variable [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] (p : SplitPhase K R S)

def layer (n d : ℕ) : Set (p.unipotent n).U :=
  {a | UnitUpper.step a.val.1 d ∧ UnitUpper.step a.val.2 d}

theorem deeper {d : ℕ} (a b : p.layer n d) :
    ∃ c : p.layer n (d+1), c.val.val * (b.val.val * a.val.val) = a.val.val * b.val.val := by
  let x := a.val.val
  let y := b.val.val
  let z := x*y*(y*x)⁻¹
  have hx := a.val.property
  have hy := b.val.property
  have hz : z ∈ (p.unipotent n).U :=
    ⟨(hx.1.mul hy.1).mul (hy.1.mul hx.1).inv,(hx.2.mul hy.2).mul (hy.2.mul hx.2).inv⟩
  exact ⟨⟨⟨z,hz⟩,a.property.1.commutator hx.1 hy.1 b.property.1,
    a.property.2.commutator hx.2 hy.2 b.property.2⟩,inv_mul_cancel_right _ _⟩

variable [CompactSpace (p.unipotent n).Domain]

def fixed_layer (p : SplitPhase K R S) (n d : ℕ) [CompactSpace (p.unipotent n).Domain] :=
  fixed (means (p.unipotent n).Domain) (fun x : p.layer n d ↦ (p.unipotent n).test x.val)

theorem descend_layer {d : ℕ} (h : Family (p.fixed_layer n (d+1))) :
    Family (p.fixed_layer n d) := by
  let D := p.unipotent n
  have comm (a b : p.layer n d) (m) (hm : m ∈ p.fixed_layer n (d+1)) :
      (m ∘ D.test a.val) ∘ D.test b.val = (m ∘ D.test b.val) ∘ D.test a.val := by
    obtain ⟨c,hc⟩ := p.deeper a b
    exact D.test_comm hc (hm.2 c)
  have st (a : p.layer n d) (m) (hm : m ∈ p.fixed_layer n (d+1)) :
      m ∘ D.test a.val ∈ p.fixed_layer n (d+1) := by
    refine ⟨pull_mean ⟨D.shift _ a.val.property,D.shift_continuous _ a.val.property⟩ m hm.1,
      fun b ↦ ?_⟩
    let b' : p.layer n d := ⟨b.val,b.property.1.down,b.property.2.down⟩
    exact (comm a b' m hm).trans (congrArg (· ∘ D.test a.val) (hm.2 b))
  obtain ⟨m,hm,hi⟩ := (h.simultaneous _ st comm).nonempty
  haveI : Nonempty D.Domain := ⟨D.proj ⟨1,UnitUpper.one,UnitUpper.one⟩⟩
  exact means_family.restrict ⟨m,hm.1,hi⟩

theorem all_layers (n : ℕ) [CompactSpace (p.unipotent n).Domain] :
    Family (p.fixed_layer n 0) := by
  let D := p.unipotent n
  have ho : 1 ∈ D.U := ⟨UnitUpper.one,UnitUpper.one⟩
  haveI : Nonempty D.Domain := ⟨D.proj ⟨1,ho⟩⟩
  have base : Family (p.fixed_layer n n) := by
    obtain ⟨m,hm⟩ := (means_family (X:=D.Domain)).nonempty
    apply means_family.restrict
    refine ⟨m,hm,fun a ↦ funext fun f ↦ ?_⟩
    have eq : a.val = (⟨1,ho⟩ : D.U) := Subtype.ext (Prod.ext a.property.1.last a.property.2.last)
    change m (D.test a.val f) = m f
    rw [eq,D.test_one]
  have aux (k : ℕ) : Family (p.fixed_layer n (n-k)) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      by_cases hk : k < n
      · have eq : n-k = n-(k+1)+1 := by omega
        rw [eq] at ih
        exact p.descend_layer ih
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k)] at ih
      rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ k+1)]
  simpa only [Nat.sub_self] using aux n

theorem right_probability (h : IsClosed p.principal) (n : ℕ)
    [CompactSpace (p.unipotent n).Domain] :
    ∃ μ : Measure (p.unipotent n).Domain, IsProbabilityMeasure μ ∧ μ.Regular ∧ (p.unipotent n).Invariant μ := by
  haveI := p.hausdorff h n
  obtain ⟨m,hm,hi⟩ := (p.all_layers n).nonempty
  exact (p.unipotent n).mean_measure hm fun x ↦ hi ⟨x,x.property.1.initial,x.property.2.initial⟩

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end


-- MirabolicCosets
section


/-! # The rational cosets in the Fourier expansion

The term indexed by a coset of N_n(K) in GL_n(K) is the Whittaker
coefficient in rank n+1 translated by the actual block matrix diag(γ,1).
-/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix MeasureTheory
universe u
set_option maxHeartbeats 1800000
variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
namespace SplitPhase

def lastBlock (n : ℕ) : Index.{u} n ⊕ Fin 1 ≃ Index.{u} (n+1) :=
  ((Equiv.sumCongr Equiv.ulift (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans Equiv.ulift.symm

def extendBlock (K : Type u) [CommRing K] (n : ℕ) :
    Matrix (Index.{u} n) (Index.{u} n) K →* Matrix (Index.{u} (n+1)) (Index.{u} (n+1)) K where
  toFun a := (fromBlocks a 0 0 (1 : Matrix (Fin 1) (Fin 1) K)).submatrix
    (lastBlock n).symm (lastBlock n).symm
  map_one' := by rw [fromBlocks_one,submatrix_one_equiv]
  map_mul' a b := by
    rw [submatrix_mul_equiv,fromBlocks_multiply]
    simp

def block (K : Type u) [CommRing K] (n : ℕ) : Mat K n →* Mat K (n+1) :=
  Units.map (extendBlock K n)

theorem block_entry (a : Mat K n) (i j : Index.{u} n ⊕ Fin 1) :
    (block K n a).val (lastBlock n i) (lastBlock n j) =
      fromBlocks a.val 0 0 (1 : Matrix (Fin 1) (Fin 1) K) i j := by
  change fromBlocks a.val 0 0 (1 : Matrix (Fin 1) (Fin 1) K)
    ((lastBlock n).symm (lastBlock n i)) ((lastBlock n).symm (lastBlock n j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem block_upper {a : Mat K n} (ha : UnitUpper a) : UnitUpper (block K n a) := by
  constructor
  · intro i j h
    obtain ⟨i,rfl⟩ := (lastBlock n).surjective i
    obtain ⟨j,rfl⟩ := (lastBlock n).surjective j
    rw [block_entry]
    rcases i with i|i <;> rcases j with j|j
    · exact ha.below i j h
    · rfl
    · rfl
    exact (h.ne (congrArg (fun x ↦ lastBlock n (Sum.inr x)) (Subsingleton.elim j i))).elim
  intro i
  obtain ⟨i,rfl⟩ := (lastBlock n).surjective i
  rw [block_entry]
  rcases i with i|i
  · exact ha.diagonal i
  exact Matrix.one_apply_eq _

def leftCoset (a b : Mat K n) : Prop := ∃ c : Mat K n, UnitUpper c ∧ c*a = b

def Cosets (K : Type u) [CommRing K] (n : ℕ) := Quot (@leftCoset K _ n)

variable [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] (p : SplitPhase K R S)

omit [IsTopologicalRing R] [IsTopologicalRing S] in
theorem diagonal_mul (a b : Mat K n) : p.diagonal (a*b) = p.diagonal a * p.diagonal b :=
  Prod.ext (map_mul _ _ _) (map_mul _ _ _)

end SplitPhase

namespace PeriodData
variable {A G : Type u} [Group A] [Group G]
  [TopologicalSpace A] [TopologicalSpace G] [ContinuousMul A] [ContinuousMul G]
  {D : PeriodData A G} {V : Submodule C.{u} (Fn A G)}

theorem Forms.coefficient_left (h : D.Forms V) {μ : Measure D.Domain} (hi : D.Invariant μ)
    (x : V) (g r : A × G) (hr : r ∈ D.R) :
    (∫ z, h.descend x (r*g) z ∂μ) = ∫ z, h.descend x g z ∂μ := by
  have hu := D.sub hr
  have e : h.descend x (r*g) = fun z ↦ h.descend x g (D.shift r hu z) := by
    funext z
    induction z using Quot.inductionOn with
    | _ y =>
      change D.weight x (r*g) y = D.weight x g ⟨y.val*r,D.mul y.property hu⟩
      unfold weight
      rw [D.add y.property hu,D.trivial r hr,mul_one,mul_assoc]
  have ht := integral_map (μ:=μ) (D.shift_continuous r hu).measurable.aemeasurable
    (h.continuous_descend x g).aestronglyMeasurable
  rw [hi.right _ hu] at ht
  rw [e,ht]

end PeriodData

namespace SplitPhase
variable [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] (p : SplitPhase K R S)
  {V : Submodule C.{u} (Fn (Mat R (n+1)) (Mat S (n+1)))}
  (h : (p.unipotent (n+1)).Forms V)
  {μ : Measure (p.unipotent (n+1)).Domain} (hi : (p.unipotent (n+1)).Invariant μ)

def term (x : V) (g : Mat R (n+1) × Mat S (n+1)) : Cosets K n → ℂ :=
  Quot.lift (fun a : Mat K n ↦ ∫ z, h.descend x (p.diagonal (block K n a) * g) z ∂μ)
    (by
      rintro a _ ⟨b,hb,rfl⟩
      dsimp only
      rw [map_mul,p.diagonal_mul,mul_assoc]
      exact (h.coefficient_left hi _ _ _ ⟨_,block_upper hb,rfl⟩).symm)

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end
