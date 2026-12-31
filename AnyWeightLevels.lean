import CoreBatch10507
import CoreBatch10498




/-! # Every prescribed local unit level is a quotient of one weight layer -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
namespace UnitScalars.DeepAxes
variable (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    {a b : ℕ} {c t : X.t → ℕ}

abbrev UnitDelta (X : Catalogue.FullSpace L p b₀ ι O) (c : X.t → ℕ) :=
  ∀ v : X.t, ι → Delta (localRing X v) (c v)

omit [DecidableEq X.WeightIndex] in
theorem finite_unitDelta (c : X.t → ℕ) : Finite (UnitDelta X c) := by
  haveI : ∀ v : X.t, Finite (Delta (localRing X v) (c v)) :=
    fun _ ↦ finite_delta _
  unfold UnitDelta
  infer_instance

/-- Actual reduction of the completed diagonal units modulo torsion times
the principal units, with a separate depth at each coefficient place. -/
def reduceUnits (X : Catalogue.FullSpace L p b₀ ι O) (c : X.t → ℕ) :
    DiagonalUnits (panels X) ι →* UnitDelta X c where
  toFun x v j := UnitLevel.project (localRing X v) (c v) ((unitsCopy (L.primes v).val).symm (x v j))
  map_one' := by
    funext v j
    exact map_one ((UnitLevel.project (localRing X v) (c v)).comp
      (unitsCopy (L.primes v).val).symm.toMonoidHom)
  map_mul' := by
    intro x y
    funext v j
    exact map_mul ((UnitLevel.project (localRing X v) (c v)).comp
      (unitsCopy (L.primes v).val).symm.toMonoidHom) (x v j) (y v j)

omit [DecidableEq X.WeightIndex] in
theorem reduceUnits_one (c : X.t → ℕ) (x : DiagonalUnits (panels X) ι) :
    reduceUnits X c x = 1 ↔ ∀ v j, ∃ ζ : (localRing X v)ˣ, IsOfFinOrder ζ ∧
      π (L.primes v).val ^ c v ∣
        ((unitsCopy (L.primes v).val).symm (x v j)).val - ζ.val := by
  constructor
  · intro hx v j
    exact (project_one_iff _ _).mp (congrFun (congrFun hx v) j)
  intro hx
  funext v j
  exact (project_one_iff _ _).mpr (hx v j)

private theorem unit_project_onto (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) :
    Function.Surjective (UnitLevel.project R d) :=
  QuotientGroup.mk'_surjective (denominator R d)

omit [DecidableEq X.WeightIndex] in
theorem reduceUnits_onto (c : X.t → ℕ) : Function.Surjective (reduceUnits X c) := by
  intro y
  choose z hz using fun (v : X.t) (j : ι) ↦ unit_project_onto
    (localRing X v) (c v) (y v j)
  refine ⟨fun v j ↦ unitsCopy (L.primes v).val (z v j),?_⟩
  funext v j
  change UnitLevel.project (localRing X v) (c v) ((unitsCopy (L.primes v).val).symm
    (unitsCopy (L.primes v).val (z v j))) = _
  rw [MulEquiv.symm_apply_apply]
  exact hz v j

def reduceInertia (r : LocalUnits X) (c : X.t → ℕ) : DiagonalInertia X →* UnitDelta X c where
  toFun x v j := UnitLevel.project (localRing X v) (c v) ((r v).δ (x (v,orderIndex ι j)))
  map_one' := by
    funext v j
    exact map_one ((UnitLevel.project (localRing X v) (c v)).comp (r v).δ)
  map_mul' := by
    intro x y
    funext v j
    exact map_mul ((UnitLevel.project (localRing X v) (c v)).comp (r v).δ)
      (x (v,orderIndex ι j)) (y (v,orderIndex ι j))

omit [DecidableEq X.WeightIndex] in
theorem reduce_convert (c : X.t → ℕ) (x : DiagonalInertia X) :
    reduceUnits X c (convertUnits (orderIndex ι) r x) = reduceInertia r c x := by
  funext v j
  exact congrArg (UnitLevel.project (localRing X v) (c v)) ((unitsCopy (L.primes v).val).symm_apply_apply _)

variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, c v ≤ a)
include hc hp ha

theorem weight_ker_le : (diagonalMap D₁ a).ker ≤ (reduceInertia r c).ker := by
  intro x hx
  have h := (kernel_product D₁ hc a x).mp hx
  apply MonoidHom.mem_ker.mpr
  funext v j
  obtain ⟨y,hy⟩ := h (v,orderIndex ι j)
  exact project_free_power (D₁ v).A (r v) (L.above v) (hp v) (ha v) _ y hy

/-- Canonical epimorphism from a power layer to a prescribed local level. -/
def weightToUnits (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, c v ≤ a) : GroupOf X.WeightIndex (p^a) →* UnitDelta X c :=
  MonoidHom.liftOfSurjective (diagonalMap D₁ a) (onto D₁ a)
    ⟨reduceInertia r c,weight_ker_le D₁ r hc hp ha⟩

theorem weightToUnits_diagonal (x : DiagonalInertia X) :
    weightToUnits D₁ r hc hp ha (diagonalMap D₁ a x) = reduceInertia r c x := by
  let e := MonoidHom.liftOfSurjective (G₃:=UnitDelta X c) (diagonalMap D₁ a) (onto D₁ a)
  let f := (⟨reduceInertia r c,weight_ker_le D₁ r hc hp ha⟩ :
    {g : DiagonalInertia X →* UnitDelta X c // (diagonalMap D₁ a).ker ≤ g.ker})
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply f)) x

theorem weightToUnits_onto : Function.Surjective (weightToUnits D₁ r hc hp ha) := by
  intro z
  obtain ⟨y,rfl⟩ := reduceUnits_onto c z
  obtain ⟨x,rfl⟩ := units_onto (orderIndex ι) r y
  exact ⟨_,(weightToUnits_diagonal D₁ r hc hp ha x).trans (reduce_convert r c x).symm⟩

theorem weightToUnits_torus (h : DeepAxes D₁ a r t) (u : DiagonalUnits (panels X) ι) :
    weightToUnits D₁ r hc hp ha (onTorus (h.entries (orderIndex ι)) u) = reduceUnits X c u := by
  obtain ⟨x,rfl⟩ := units_onto (orderIndex ι) r u
  rw [h.value,weightToUnits_diagonal,reduce_convert]

theorem weightToUnits_matrix (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    (x : allFactors (lower X ht).K) :
    weightToUnits D₁ r hc hp ha (h.weight ht x) = (reduceUnits X c (readUnits X ht x))⁻¹ := by
  rw [h.read_weight,map_inv,weightToUnits_torus D₁ r hc hp ha h]

theorem weightToUnits_rep (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    (u : DiagonalUnits (panels X) ι) :
    weightToUnits D₁ r hc hp ha (h.weight ht (representative (frames X) ht u)⁻¹) =
      reduceUnits X c u := by
  obtain ⟨x,rfl⟩ := units_onto (orderIndex ι) r u
  rw [h.on_units,weightToUnits_diagonal,reduce_convert]

theorem weightToUnits_change (hab : a ≤ b) (g : GroupOf X.WeightIndex (p^b)) :
    weightToUnits D₁ r hc hp ha
      (BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p hab) g) =
      weightToUnits D₁ r hc hp (fun v ↦ (ha v).trans hab) g := by
  obtain ⟨x,rfl⟩ := onto D₁ b g
  rw [UnitScalars.compatible D₁ hab,weightToUnits_diagonal,weightToUnits_diagonal]

omit ha in
theorem all_unit_levels (c : X.t → ℕ) (n : ℕ) :
    ∃ i : ℕ, n ≤ i ∧ (∀ v, c v ≤ i) ∧
      ∃ f : GroupOf X.WeightIndex (p^i) →* UnitDelta X c,
        Function.Surjective f ∧
        (∀ x, f (diagonalMap D₁ i x) = reduceInertia r c x) ∧
        (∀ {t : X.t → ℕ} (h : DeepAxes D₁ i r t) (ht : ∀ v, 0 < t v)
          (x : allFactors (lower X ht).K),
          f (h.weight ht x) = (reduceUnits X c (readUnits X ht x))⁻¹) := by
  obtain ⟨m,hm⟩ := (Set.finite_range c).bddAbove
  have hi : ∀ v, c v ≤ max n m := fun v ↦
    (hm (Set.mem_range_self v)).trans (le_max_right _ _)
  exact ⟨_,le_max_left _ _,hi,weightToUnits D₁ r hc hp hi,
    weightToUnits_onto D₁ r hc hp hi,weightToUnits_diagonal D₁ r hc hp hi,
    fun h ht x ↦ weightToUnits_matrix D₁ r hc hp hi h ht x⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.all_unit_levels
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.weightToUnits_matrix
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.weightToUnits_change

