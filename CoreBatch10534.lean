import AnyWeightLevels
import CoreBatch10519
import CoreBatch10247
import CoreBatch10238
import CoreBatch10498
import CoreBatch10515


-- AnyWeightReverse
section



/-! # Deep unit levels map onto the prescribed weight layer -/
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


omit [DecidableEq X.WeightIndex] in
theorem reduceInertia_onto (c : X.t → ℕ) : Function.Surjective (reduceInertia r c) := by
  intro z
  obtain ⟨y,rfl⟩ := reduceUnits_onto c z
  obtain ⟨x,rfl⟩ := units_onto (orderIndex ι) r y
  exact ⟨x,(reduce_convert r c x).symm⟩

variable {D₁ r} (h : DeepAxes D₁ a r t)

theorem inertia_ker_le (h : DeepAxes D₁ a r t) :
    (reduceInertia r t).ker ≤ (diagonalMap D₁ a).ker := by
  intro x hx
  have he := MonoidHom.mem_ker.mp hx
  apply MonoidHom.mem_ker.mpr
  apply Finset.prod_eq_one
  rintro ⟨v,j⟩ _
  obtain ⟨k,rfl⟩ := (orderIndex ι).surjective j
  exact h.kill_close (v:=v) _ (x (v,orderIndex ι k)) (congrFun (congrFun he v) k)

def unitsToWeight (h : DeepAxes D₁ a r t) :
    UnitDelta X t →* GroupOf X.WeightIndex (p^a) :=
  MonoidHom.liftOfSurjective (reduceInertia r t) (reduceInertia_onto r t)
    ⟨diagonalMap D₁ a,inertia_ker_le h⟩

theorem unitsToWeight_diagonal (x : DiagonalInertia X) :
    unitsToWeight h (reduceInertia r t x) = diagonalMap D₁ a x := by
  let e := MonoidHom.liftOfSurjective (G₃:=GroupOf X.WeightIndex (p^a))
    (reduceInertia r t) (reduceInertia_onto r t)
  let f := (⟨diagonalMap D₁ a,inertia_ker_le h⟩ :
    {g : DiagonalInertia X →* GroupOf X.WeightIndex (p^a) // (reduceInertia r t).ker ≤ g.ker})
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply f)) x

theorem unitsToWeight_onto : Function.Surjective (unitsToWeight h) := by
  intro y
  obtain ⟨x,rfl⟩ := onto D₁ a y
  exact ⟨_,unitsToWeight_diagonal h x⟩

theorem unitsToWeight_torus (x : DiagonalUnits (panels X) ι) :
    unitsToWeight h (reduceUnits X t x) = onTorus (h.entries (orderIndex ι)) x := by
  obtain ⟨y,rfl⟩ := units_onto (orderIndex ι) r x
  rw [h.value,reduce_convert,unitsToWeight_diagonal]

theorem unitsToWeight_matrix (ht : ∀ v, 0 < t v) (x : allFactors (lower X ht).K) :
    unitsToWeight h (reduceUnits X t (readUnits X ht x))⁻¹ = h.weight ht x := by
  rw [h.read_weight,map_inv,unitsToWeight_torus]

theorem back_to_weight (hc : ∀ v, Compared X v)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∀ v, t v ≤ b) (hab : a ≤ b) (g : GroupOf X.WeightIndex (p^b)) :
    unitsToWeight h (weightToUnits D₁ r hc hp hb g) =
      BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p hab) g := by
  obtain ⟨x,rfl⟩ := onto D₁ b g
  rw [weightToUnits_diagonal,unitsToWeight_diagonal,UnitScalars.compatible D₁ hab]



end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unitsToWeight_onto
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.back_to_weight


end


-- AnyWeightTransition
section


/-! # Compatibility under arbitrary changes of local depths -/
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

variable {d : X.t → ℕ} (hcd : ∀ v, c v ≤ d v)

omit [DecidableEq X.WeightIndex] in
theorem reduceUnits_ker_le (hcd : ∀ v, c v ≤ d v) :
    (reduceUnits X d).ker ≤ (reduceUnits X c).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply (reduceUnits_one c x).mpr
  intro v j
  obtain ⟨ζ,hζ,he⟩ := (reduceUnits_one d x).mp hx v j
  exact ⟨ζ,hζ,(pow_dvd_pow _ (hcd v)).trans he⟩

def lowerUnits (hcd : ∀ v, c v ≤ d v) : UnitDelta X d →* UnitDelta X c :=
  MonoidHom.liftOfSurjective (reduceUnits X d) (reduceUnits_onto d)
    ⟨reduceUnits X c,reduceUnits_ker_le hcd⟩

omit [DecidableEq X.WeightIndex] in
theorem lowerUnits_apply (x : DiagonalUnits (panels X) ι) :
    lowerUnits hcd (reduceUnits X d x) = reduceUnits X c x := by
  let e := MonoidHom.liftOfSurjective (G₃:=UnitDelta X c) (reduceUnits X d)
    (reduceUnits_onto d)
  let f := (⟨reduceUnits X c,reduceUnits_ker_le hcd⟩ :
    {g : DiagonalUnits (panels X) ι →* UnitDelta X c // (reduceUnits X d).ker ≤ g.ker})
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply f)) x

omit [DecidableEq X.WeightIndex] in
theorem lowerUnits_onto : Function.Surjective (lowerUnits hcd) := by
  intro z
  obtain ⟨x,rfl⟩ := reduceUnits_onto c z
  exact ⟨_,lowerUnits_apply hcd x⟩

theorem weightToUnits_lower (hc : ∀ v, Compared X v)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hd : ∀ v, d v ≤ b) (ha : ∀ v, c v ≤ a) (hab : a ≤ b)
    (x : GroupOf X.WeightIndex (p^b)) :
    lowerUnits hcd (weightToUnits D₁ r hc hp hd x) =
      weightToUnits D₁ r hc hp ha
        (BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p hab) x) := by
  obtain ⟨y,rfl⟩ := onto D₁ b x
  rw [UnitScalars.compatible D₁ hab,weightToUnits_diagonal,weightToUnits_diagonal,
    ← reduce_convert,← reduce_convert,lowerUnits_apply]

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.weightToUnits_lower


end


-- AnyWeightComparison
section



/-! # The two cofinal quotient systems have the same transition maps -/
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


variable {D₁ r} {d : X.t → ℕ} (h : DeepAxes D₁ a r t)

omit [DecidableEq X.WeightIndex] in
theorem lowerUnits_inertia (hcd : ∀ v, c v ≤ d v) (x : DiagonalInertia X) :
    lowerUnits hcd (reduceInertia r d x) = reduceInertia r c x := by
  rw [← reduce_convert,← reduce_convert,lowerUnits_apply]

omit [DecidableEq X.WeightIndex] in
theorem lowerUnits_id (x : UnitDelta X c) :
    lowerUnits (c:=c) (d:=c) (fun _ ↦ le_rfl) x = x := by
  obtain ⟨y,rfl⟩ := reduceUnits_onto c x
  exact lowerUnits_apply _ y

omit [DecidableEq X.WeightIndex] in
theorem lowerUnits_comp (hcd : ∀ v, c v ≤ d v) (hdt : ∀ v, d v ≤ t v) (x : UnitDelta X t) :
    lowerUnits hcd (lowerUnits hdt x) =
      lowerUnits (c:=c) (d:=t) (fun v ↦ (hcd v).trans (hdt v)) x := by
  obtain ⟨y,rfl⟩ := reduceUnits_onto t x
  rw [lowerUnits_apply,lowerUnits_apply,lowerUnits_apply]

theorem back_to_units (hc : ∀ v, Compared X v)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, c v ≤ a) (hct : ∀ v, c v ≤ t v) (x : UnitDelta X t) :
    weightToUnits D₁ r hc hp ha (unitsToWeight h x) = lowerUnits hct x := by
  obtain ⟨y,rfl⟩ := reduceInertia_onto r t x
  rw [unitsToWeight_diagonal,weightToUnits_diagonal,lowerUnits_inertia]

theorem unitsToWeight_lower (k : DeepAxes D₁ b r d)
    (htd : ∀ v, t v ≤ d v) (hab : a ≤ b) (x : UnitDelta X d) :
    unitsToWeight h (lowerUnits htd x) =
      BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p hab) (unitsToWeight k x) := by
  obtain ⟨y,rfl⟩ := reduceInertia_onto r d x
  rw [lowerUnits_inertia,unitsToWeight_diagonal,unitsToWeight_diagonal,
    UnitScalars.compatible D₁ hab]

theorem deep_unit_levels (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    (a : ℕ) (c : X.t → ℕ) :
    ∃ t : X.t → ℕ, (∀ v, 0 < t v) ∧ (∀ v, c v ≤ t v) ∧
      ∃ h : DeepAxes D₁ a r t, Function.Surjective (unitsToWeight h) := by
  obtain ⟨m,hm⟩ := sufficiently_deep D₁ a r
  let t (v : X.t) := max (c v) m + 1
  have h : DeepAxes D₁ a r t := hm t (fun v ↦
    (le_max_right _ _).trans (Nat.le_succ _))
  exact ⟨t,fun _ ↦ Nat.succ_pos _,fun _ ↦ (le_max_left _ _).trans (Nat.le_succ _),
    h,unitsToWeight_onto h⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.back_to_units
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unitsToWeight_lower
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.deep_unit_levels


end


-- AnyWeightSeen
section



/-! # The unit-quotient square on a common refinement of the two cuts -/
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
    {i j k : ℕ} {c d : X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ]

/-- On a common refinement, each quotient reads the same units at its own
congruence depth. The auxiliary factor passes through unchanged. -/
theorem seenAt_diagonal (hi : ∀ v, d v ≤ i) (hik : i ≤ k)
    (u : DiagonalInertia X) (z : Δ) :
    Cut.seenAt (Δ:=fun a ↦ GroupOf X.WeightIndex (p^a) × Δ)
      (fun a ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ))
      ((weightToUnits D₁ r hc hp hi).prodMap (MonoidHom.id Δ)) hik
      (diagonalMap D₁ k u,z) = (reduceInertia r d u,z) := by
  induction k, hik using Nat.le_induction with
  | base =>
    unfold Cut.seenAt
    rw [Nat.leRecOn_self]
    exact Prod.ext (weightToUnits_diagonal D₁ r hc hp hi u) rfl
  | succ k hk ih =>
    unfold Cut.seenAt
    rw [Nat.leRecOn_succ hk]
    rw [MonoidHom.comp_apply]
    have he : ((BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ k))).prodMap (MonoidHom.id Δ))
        (diagonalMap D₁ (k+1) u,z) = (diagonalMap D₁ k u,z) :=
      Prod.ext (UnitScalars.compatible D₁ (Nat.le_succ k) u) rfl
    rw [he]
    exact ih

/-- This is precisely the last argument of Cut.changeAt for arbitrary
ordered local depths, even if the source stages are in the opposite order. -/
theorem seenAt_units (hcd : ∀ v, c v ≤ d v) (hi : ∀ v, d v ≤ i)
    (hj : ∀ v, c v ≤ j) (hik : i ≤ k) (hjk : j ≤ k)
    (x : GroupOf X.WeightIndex (p^k) × Δ) :
    ((lowerUnits hcd).prodMap (MonoidHom.id Δ))
      (Cut.seenAt (Δ:=fun a ↦ GroupOf X.WeightIndex (p^a) × Δ)
        (fun a ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
          (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ))
        ((weightToUnits D₁ r hc hp hi).prodMap (MonoidHom.id Δ)) hik x) =
    Cut.seenAt (Δ:=fun a ↦ GroupOf X.WeightIndex (p^a) × Δ)
      (fun a ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ))
      ((weightToUnits D₁ r hc hp hj).prodMap (MonoidHom.id Δ)) hjk x := by
  rcases x with ⟨x,z⟩
  obtain ⟨u,rfl⟩ := onto D₁ k x
  rw [seenAt_diagonal D₁ r hc hp hi hik,seenAt_diagonal D₁ r hc hp hj hjk]
  exact Prod.ext (lowerUnits_inertia hcd u) rfl

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.seenAt_units


end


-- AnyWeightChange
section



/-! # Geometric change between the actual finite unit quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18200000
set_option synthInstance.maxHeartbeats 1400000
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
    {i j : ℕ} {c d : X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ]

open IsLocalRing MonoidAlgebra BUFM.InverseBases
variable {A I W : Type u} [CommRing W] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} {Y : ℕ → Type u}
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    [∀ a, MulAction (GroupOf X.WeightIndex (p^a) × Δ) (Y a)]
    (L₀ : GoodLabels I O) (S₁ : ∀ a, Site R O (GroupOf X.WeightIndex (p^a) × Δ) (Y a))
    (D : ∀ a, Link (S₁ a) (S₁ (a+1)) ((BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ)))
    {e : W ≃+* scalars (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))}

/-- For c ≤ d the change is the fibre sum on actual adelic points. Both
finite modules are free. QuotientValue records surjectivity on rings and
modules, the scalar kernel and the induced tensor equivalence. -/
theorem unit_geometricChange
    (H : Over (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀) e)
    (hcd : ∀ v, c v ≤ d v) (hi : ∀ v, d v ≤ i) (hj : ∀ v, c v ≤ j)
    (U : Cut (S₁ i) ((weightToUnits D₁ r hc hp hi).prodMap (MonoidHom.id Δ)))
    (V : Cut (S₁ j) ((weightToUnits D₁ r hc hp hj).prodMap (MonoidHom.id Δ))) :
    letI : Finite (UnitDelta X d) := finite_unitDelta d
    letI : Finite (UnitDelta X c) := finite_unitDelta c
    let f := (lowerUnits hcd).prodMap (MonoidHom.id Δ)
    let Z := sections (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀)
    Module.Finite (MonoidAlgebra O (UnitDelta X d × Δ)) (U.site.M L₀) ∧
    Module.Free (MonoidAlgebra O (UnitDelta X d × Δ)) (U.site.M L₀) ∧
    ∃ h : U.site.M L₀ →ₛₗ[mapDomainRingHom O f] V.site.M L₀,
      (∀ x : Z, h (U.sum L₀ (x.1 i)) = V.sum L₀ (x.1 j)) ∧
      (∀ t : U.site.M L₀ →ₛₗ[mapDomainRingHom O f] V.site.M L₀,
        (∀ x : Z, t (U.sum L₀ (x.1 i)) = V.sum L₀ (x.1 j)) → t = h) ∧
      Cut.IsFibreSum L₀ f U V h ∧
      (∀ t : U.site.M L₀ → V.site.M L₀, Cut.IsFibreSum L₀ f U V t → t = ⇑h) ∧
      QuotientValue h := by
  letI : Finite (UnitDelta X d) := finite_unitDelta d
  letI : Finite (UnitDelta X c) := finite_unitDelta c
  exact Cut.geometricChange (Δ:=fun a ↦ GroupOf X.WeightIndex (p^a) × Δ)
    (X:=Y) (S:=S₁) (e:=e) (c:=(lowerUnits hcd).prodMap (MonoidHom.id Δ)) L₀
    (fun a ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ))
    D H U V (fun a ↦ fixed_surjective (reduces_onto D₁ (Nat.le_succ a)))
    (fixed_surjective (weightToUnits_onto D₁ r hc hp hi))
    (fixed_surjective (weightToUnits_onto D₁ r hc hp hj))
    (le_max_left i j) (le_max_right i j)
    (seenAt_units (Δ:=Δ) D₁ r hc hp hcd hi hj (le_max_left i j) (le_max_right i j))

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_geometricChange


end


-- AnyChain
section


/-! # Specializations to a sequence of actual unit levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2500000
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
    {i : ℕ → ℕ} {c : ℕ → X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ]

open IsLocalRing MonoidAlgebra BUFM.InverseBases
variable {A I W : Type u} [CommRing W] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} {Y : ℕ → Type u}
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    [∀ a, MulAction (GroupOf X.WeightIndex (p^a) × Δ) (Y a)]
    (L₀ : GoodLabels I O) (S₁ : ∀ a, Site R O (GroupOf X.WeightIndex (p^a) × Δ) (Y a))
    (D : ∀ a, Link (S₁ a) (S₁ (a+1)) ((BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ)))
    {e : W ≃+* scalars (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))}

local instance unitFin (d : X.t → ℕ) : Finite (UnitDelta X d) := finite_unitDelta d

theorem unit_sums
    (H : Over (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀) e)
    (hstep : ∀ j v, c j v ≤ c (j+1) v)
    (hi : ∀ j v, c j v ≤ i j)
    (U : ∀ j, Cut (S₁ (i j)) ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))) :
    let Z := sections (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀)
    ∃ G : ∀ j, (U (j+1)).site.M L₀ →ₛₗ[mapDomainRingHom O
        ((lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))] (U j).site.M L₀,
      (∀ j (x : Z), G j ((U (j+1)).sum L₀ (x.1 (i (j+1)))) = (U j).sum L₀ (x.1 (i j))) ∧
      (∀ j, Cut.IsFibreSum L₀ ((lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))
         (U (j+1)) (U j) (G j)) ∧
      (∀ j, QuotientValue (G j)) := by
  have h := fun j ↦ unit_geometricChange D₁ r hc hp L₀ S₁ D H
    (hstep j) (hi (j+1)) (hi j) (U (j+1)) (U j)
  let G := fun j ↦ (h j).2.2.choose
  have eqn := fun j ↦ (h j).2.2.choose_spec
  exact ⟨G,fun j ↦ (eqn j).1,fun j ↦ (eqn j).2.2.1,fun j ↦ (eqn j).2.2.2.2⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_sums

end


-- AnyWeightTower
section



/-! # The cofinal systems of ideals on the two completed group rings -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 980000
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
    {i : ℕ → ℕ} {c : ℕ → X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ]

omit [NumberField K] in
theorem seenAt_identity {i k : ℕ} (hik : i ≤ k)
    (u : DiagonalInertia X) (z : Δ) :
    Cut.seenAt (Δ:=fun a ↦ GroupOf X.WeightIndex (p^a) × Δ)
      (fun a ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ))
      (MonoidHom.id (GroupOf X.WeightIndex (p^i) × Δ)) hik
      (diagonalMap D₁ k u,z) = (diagonalMap D₁ i u,z) := by
  induction k, hik using Nat.le_induction with
  | base =>
    unfold Cut.seenAt
    rw [Nat.leRecOn_self]
    rfl
  | succ k hk ih =>
    unfold Cut.seenAt
    rw [Nat.leRecOn_succ hk]
    rw [MonoidHom.comp_apply]
    have he : ((BUFM.Diagonal.reductionMap X.WeightIndex
        (pow_dvd_pow p (Nat.le_succ k))).prodMap (MonoidHom.id Δ))
        (diagonalMap D₁ (k+1) u,z) = (diagonalMap D₁ k u,z) :=
      Prod.ext (UnitScalars.compatible D₁ (Nat.le_succ k) u) rfl
    rw [he]
    exact ih


open MonoidAlgebra BUFM.InverseBases

abbrev powerTransitions (X : Catalogue.FullSpace L p b₀ ι O) (Δ : Type u) [CommGroup Δ] :=
  GroupRing.fixed (G:=fun n ↦ GroupOf X.WeightIndex (p^n)) O Δ
    (fun n ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ n)))

abbrev unitTower (B Δ : Type u) [CommRing B] [CommGroup Δ]
    (hstep : ∀ j v, c j v ≤ c (j+1) v) (j : ℕ) :
    MonoidAlgebra B (UnitDelta X (c (j+1)) × Δ) →+* MonoidAlgebra B (UnitDelta X (c j) × Δ) :=
  mapDomainRingHom B ((lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))

variable {W : Type u} [CommRing W]
    (e : W ≃+* scalars (R:=fun n ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^n) × Δ))
      (powerTransitions X Δ)) (hi : ∀ j v, c j v ≤ i j)

/-- Project to a power layer and then to the given finite unit quotient. -/
abbrev unitBeta (j : ℕ) : W →+* MonoidAlgebra O (UnitDelta X (c j) × Δ) :=
  (mapDomainRingHom O ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))).comp
    ((atRing (R:=fun n ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^n) × Δ))
      (powerTransitions X Δ) (i j)).comp e.toRingHom)

theorem unitBeta_compatible (hstep : ∀ j v, c j v ≤ c (j+1) v) (j : ℕ) (a : W) :
    unitTower O Δ hstep j (unitBeta D₁ r hc hp e hi (j+1) a) =
      unitBeta D₁ r hc hp e hi j a :=
  Cut.scalar_factor (O:=O) (Δ:=fun t ↦ GroupOf X.WeightIndex (p^t) × Δ)
    (q:=(weightToUnits D₁ r hc hp (hi (j+1))).prodMap (MonoidHom.id Δ))
    (r:=(weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))
    (c:=(lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))
    (fun t ↦ (BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ t))).prodMap (MonoidHom.id Δ))
    (le_max_left (i (j+1)) (i j)) (le_max_right (i (j+1)) (i j))
    (seenAt_units (Δ:=Δ) D₁ r hc hp (hstep j) (hi (j+1)) (hi j) _ _) (e a)

theorem unitBeta_onto (j : ℕ) : Function.Surjective (unitBeta D₁ r hc hp e hi j) := by
  have hs (n : ℕ) : Function.Surjective (powerTransitions X Δ n) :=
    map_onto O (fixed_surjective (D:=Δ) (reduces_onto D₁ (Nat.le_succ n)))
  exact (map_onto O (fixed_surjective (D:=Δ) (weightToUnits_onto D₁ r hc hp (hi j)))).comp
    ((atRing_surjective (R:=fun n ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^n) × Δ))
      (powerTransitions X Δ) hs (i j)).comp e.surjective)

/-- Recover a weight projection from any unit level deep enough to
carry its axes. The two power indices need not be ordered. -/
theorem recover_power (j n : ℕ) (h : DeepAxes D₁ n r (c j)) (a : W) :
    mapDomainRingHom O (h.unitsToWeight.prodMap (MonoidHom.id Δ))
      (unitBeta D₁ r hc hp e hi j a) = (e a).1 n := by
  let d (t : ℕ) := (BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ t))).prodMap (MonoidHom.id Δ)
  let q := (weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ)
  let f := h.unitsToWeight.prodMap (MonoidHom.id Δ)
  let g := MonoidHom.id (GroupOf X.WeightIndex (p^n) × Δ)
  have hd : ∀ x : GroupOf X.WeightIndex (p^max (i j) n) × Δ,
      f (Cut.seenAt (Δ:=fun t ↦ GroupOf X.WeightIndex (p^t) × Δ)
        d q (le_max_left (i j) n) x) =
      Cut.seenAt (Δ:=fun t ↦ GroupOf X.WeightIndex (p^t) × Δ)
        d g (le_max_right (i j) n) x := by
    rintro ⟨x,z⟩
    obtain ⟨u,rfl⟩ := onto D₁ (max (i j) n) x
    unfold d q g
    rw [seenAt_diagonal D₁ r hc hp (hi j) (le_max_left (i j) n),
      seenAt_identity D₁ (le_max_right (i j) n)]
    exact Prod.ext (h.unitsToWeight_diagonal u) rfl
  have he := Cut.scalar_factor (O:=O) (Δ:=fun t ↦ GroupOf X.WeightIndex (p^t) × Δ)
    (q:=q) (r:=g) (c:=f) d (le_max_left (i j) n) (le_max_right (i j) n) hd (e a)
  exact he.trans (show mapDomainRingHom O g ((e a).1 n) = (e a).1 n from Finsupp.mapDomain_id)

/-- The four inputs for cofinalPresentation. The congruence depths must
increase. The choice of the dominating power indices is unrestricted. -/
theorem unitTower_cofinal (hstep : ∀ j v, c j v ≤ c (j+1) v)
    (hdeep : ∀ n : ℕ, ∃ j, ∀ v, n ≤ c j v) :
    (∀ j a, unitTower O Δ hstep j (unitBeta D₁ r hc hp e hi (j+1) a) =
      unitBeta D₁ r hc hp e hi j a) ∧
    (∀ j, Function.Surjective (unitBeta D₁ r hc hp e hi j)) ∧
    (∀ n, ∃ j, RingHom.ker (unitBeta D₁ r hc hp e hi j) ≤
      RingHom.ker ((atRing (R:=fun t ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^t) × Δ))
        (powerTransitions X Δ) n).comp e.toRingHom)) ∧
    (∀ j, ∃ n, RingHom.ker ((atRing
      (R:=fun t ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^t) × Δ))
      (powerTransitions X Δ) n).comp e.toRingHom) ≤ RingHom.ker (unitBeta D₁ r hc hp e hi j)) := by
  refine ⟨unitBeta_compatible D₁ r hc hp e hi hstep,unitBeta_onto D₁ r hc hp e hi,?_,?_⟩
  · intro n
    obtain ⟨m,hm⟩ := sufficiently_deep D₁ n r
    obtain ⟨j,hj⟩ := hdeep m
    refine ⟨j,?_⟩
    intro a ha
    change (e a).1 n = 0
    rw [← recover_power D₁ r hc hp e hi j n (hm (c j) hj),RingHom.mem_ker.mp ha,map_zero]
  intro j
  refine ⟨i j,?_⟩
  intro a ha
  exact (congrArg (mapDomainRingHom O
    ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ)))
    (RingHom.mem_ker.mp ha)).trans (map_zero _)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unitTower_cofinal


end


-- AnyChainMap
section



/-! # Compatible evaluations at arbitrary prescribed unit depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2500000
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
    {i : ℕ → ℕ} {c : ℕ → X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ]

open IsLocalRing MonoidAlgebra BUFM.InverseBases
variable {A I W : Type u} [CommRing W] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} {Y : ℕ → Type u}
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    [∀ a, MulAction (GroupOf X.WeightIndex (p^a) × Δ) (Y a)]
    (L₀ : GoodLabels I O) (S₁ : ∀ a, Site R O (GroupOf X.WeightIndex (p^a) × Δ) (Y a))
    (D : ∀ a, Link (S₁ a) (S₁ (a+1)) ((BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ)))
    {e : W ≃+* scalars (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))}

local instance unitFinite (d : X.t → ℕ) : Finite (UnitDelta X d) := finite_unitDelta d

theorem unit_projection
    (H : Over (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀) e)
    (hi : ∀ j v, c j v ≤ i j)
    (U : ∀ j, Cut (S₁ (i j)) ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))) :
    let Z := sections (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (powerTransitions X Δ)
      (fun a ↦ (D a).transition L₀)
    letI := Module.compHom Z e.toRingHom
    ∃ z : ∀ j, Z →ₛₗ[unitBeta D₁ r hc hp e hi j] (U j).site.M L₀,
      (∀ j x, z j x = (U j).sum L₀ (x.1 (i j))) ∧
      ∀ j, QuotientValue (W:=W) (B:=MonoidAlgebra O (UnitDelta X (c j) × Δ))
        (M:=Z) (N:=(U j).site.M L₀) (α:=unitBeta D₁ r hc hp e hi j) (z j) := by
  let Z := sections (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
    (M:=fun a ↦ (S₁ a).M L₀) (powerTransitions X Δ)
    (fun a ↦ (D a).transition L₀)
  letI := Module.compHom Z e.toRingHom
  let z (j : ℕ) : Z →ₛₗ[unitBeta D₁ r hc hp e hi j] (U j).site.M L₀ :=
    InverseBases.through (A:=W) (S:=MonoidAlgebra O (GroupOf X.WeightIndex (p^(i j)) × Δ))
      (B:=MonoidAlgebra O (UnitDelta X (c j) × Δ)) (P:=Z) (M:=(S₁ (i j)).M L₀)
      (N:=(U j).site.M L₀)
      (ψ:=(atRing (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
        (powerTransitions X Δ) (i j)).comp e.toRingHom)
      (ρ:=mapDomainRingHom O ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ)))
      (InverseBases.evaluate
      (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (φ:=powerTransitions X Δ)
      (f:=fun a ↦ (D a).transition L₀) e (i j)) ((U j).sum L₀)
  refine ⟨z,fun _ _ ↦ rfl,?_⟩
  intro j
  exact (U j).evaluates (S:=S₁) (L:=L₀) (i:=i j)
    (fixed_surjective (weightToUnits_onto D₁ r hc hp (hi j))) H

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_projection



end


-- AnyActualResult
section


/-! # The Simultaneous geometric and module conclusions on one congruence sequence -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 98000000
set_option synthInstance.maxHeartbeats 3400000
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
    {i : ℕ → ℕ} {c : ℕ → X.t → ℕ}


open BUFM.Control.FixedDepth
variable (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ]

open IsLocalRing MonoidAlgebra BUFM.InverseBases
variable {A I W : Type u} [CommRing W] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} {Y : ℕ → Type u}
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    [∀ a, MulAction (GroupOf X.WeightIndex (p^a) × Δ) (Y a)]
    (L₀ : GoodLabels I O) (S₁ : ∀ a, Site R O (GroupOf X.WeightIndex (p^a) × Δ) (Y a))
    (D : ∀ a, Link (S₁ a) (S₁ (a+1)) ((BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ a))).prodMap (MonoidHom.id Δ)))
    {e : W ≃+* scalars (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))}

local instance actualFin (t : X.t → ℕ) : Finite (UnitDelta X t) := finite_unitDelta t

/-- The pointwise scalar identification, actual fibre sums and full
control use the very same finite quotients. The power-layer sequence
is an arbitrary termwise bound and need not be monotone. -/
def ActualChain
    (hstep : ∀ j v, c j v ≤ c (j+1) v)
    (hi : ∀ j v, c j v ≤ i j)
    (U : ∀ j, Cut (S₁ (i j)) ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))) : Prop :=
    let Z := sections (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (powerTransitions X Δ)
      (fun a ↦ (D a).transition L₀)
    letI := Module.compHom Z e.toRingHom
    ∃ ξ : W ≃+* scalars (R:=fun j ↦ MonoidAlgebra O (UnitDelta X (c j) × Δ)) (unitTower O Δ hstep),
      (∀ a j, (ξ a).1 j = unitBeta D₁ r hc hp e hi j a) ∧
      ∃ G : ∀ j, (U (j+1)).site.M L₀ →ₛₗ[unitTower O Δ hstep j] (U j).site.M L₀,
        (∀ j, Cut.IsFibreSum L₀ ((lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))
           (U (j+1)) (U j) (G j)) ∧
        (∀ j, QuotientValue (G j)) ∧
        Over (R:=fun j ↦ MonoidAlgebra O (UnitDelta X (c j) × Δ))
          (M:=fun j ↦ (U j).site.M L₀) (unitTower O Δ hstep) G ξ ∧
        (let Z' := sections (R:=fun j ↦ MonoidAlgebra O (UnitDelta X (c j) × Δ))
           (M:=fun j ↦ (U j).site.M L₀) (unitTower O Δ hstep) G
         letI := Module.compHom Z' ξ.toRingHom
         ∃ Φ : Z ≃ₗ[W] Z', ∀ x j, (Φ x).1 j = (U j).sum L₀ (x.1 (i j)))

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- AnyUnitAxis
section


/-! # Retaining the same diagonal subgroup at every allowed lower depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.UnitLevel
open Primes IsLocalRing OrdinaryGroup Control
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {c b : ℕ}

theorem project_congr {x y : (O v)ˣ} (h : π v ^ c ∣ x.val - y.val) :
    project (O v) c x = project (O v) c y := by
  apply div_eq_one.mp
  rw [← map_div,project_one_iff]
  refine ⟨1,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩,?_⟩
  have e : (x / y).val - (1 : (O v)ˣ).val = (x.val - y.val) * (y⁻¹).val := by
    rw [sub_mul,Units.mul_inv,Units.val_one]
    rfl
  rw [e]
  exact dvd_mul_of_dvd_left h _

def axis (v : Place K) (h : c ≤ b) : FiniteAxis (panel v) b (Delta (O v) c) where
  f := (project (O v) c).comp (unitsCopy v).symm.toMonoidHom
  same x y he :=
    project_congr (v:=v) (x:=(unitsCopy v).symm x) (y:=(unitsCopy v).symm y)
      (dvd_trans (pow_dvd_pow _ h) ((copy_eq (v:=v) (b:=b)).mp he))

theorem finite_diagonal {P : Panel.Place.{u}} {D ι : Type u} [CommGroup D]
    (a : FiniteAxis P b D) (hb : 0 < b) (i : ι) :
    diagonals P b (fun _ : ι ↦ a.image) i =
      {x | ∃ y : P.Oˣ, y.val.val = x ∧ a.f y = 1} := by
  ext x
  constructor
  · rintro ⟨y,rfl,u,hu,he⟩
    have hy : P.red y ≠ 0 := by
      change OrdinaryGroup.first P hb (modπ P b y) ≠ 0
      rw [he]
      exact (u.isUnit.map _).ne_zero
    let w := (P.unit y hy).unit
    refine ⟨w,rfl,(a.image_iff w).mp ?_⟩
    rwa [show Units.map (modπ P b).toMonoidHom w = u from Units.ext he]
  rintro ⟨w,rfl,hw⟩
  exact ⟨w.val,rfl,_,(a.image_iff w).mpr hw,rfl⟩

end BUFM.PositiveBG.PlaceRing.UnitLevel
end
#print axioms BUFM.PositiveBG.PlaceRing.UnitLevel.finite_diagonal
#print axioms BUFM.PositiveBG.PlaceRing.UnitLevel.project_congr



end


-- AnyUnitShape
section


/-! # The actual two-depth matrix subgroup at every place -/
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
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
namespace UnitScalars.DeepAxes
variable {b c t : X.t → ℕ} (hb : ∀ v, 0 < b v) (hcb : ∀ v, c v ≤ b v)

def integralShape (X : Catalogue.FullSpace L p b₀ ι O)
    {b c : X.t → ℕ} (hb : ∀ v, 0 < b v) (hcb : ∀ v, c v ≤ b v) :
    (primary X).Shape where
  K v := OrdinaryGroup.retained (fun _ : ι ↦ axis (L.primes (Subtype.val (show ↥X.t from v))).val (hcb v))
  b := b
  D v := OrdinaryGroup.diagonals (panels X v) (b v) (fun _ : ι ↦ (axis (L.primes (Subtype.val (show ↥X.t from v))).val (hcb v)).image)
  atPlace v := ⟨(frames X v).small.upper,(OrdinaryGroup.ordinary (hb v)).level,(OrdinaryGroup.ordinary (hb v)).diagonal⟩

theorem integralShape_deeper (ht : ∀ v, 0 < t v) (hct : ∀ v, c v ≤ t v)
    (hbt : ∀ v, b v ≤ t v) :
    Grid.Deeper (integralShape X hb hcb) (integralShape X ht hct) := by
  refine ⟨?_,hbt⟩
  funext v i
  exact (finite_diagonal (axis (L.primes (Subtype.val (show ↥X.t from v))).val (hct v)) (ht v) i).trans
    (finite_diagonal (axis (L.primes (Subtype.val (show ↥X.t from v))).val (hcb v)) (hb v) i).symm

theorem integralShape_le :
    allFactors (integralShape X hb hcb).K ≤ allFactors (lower X hb).K :=
  fun _ hx v hv ↦ retained_le (hx v hv)

theorem integralShape_kernel (x : allFactors (lower X hb).K) :
    x.val ∈ allFactors (integralShape X hb hcb).K ↔ reduceUnits X c (readUnits X hb x) = 1 := by
  constructor
  · intro hx
    funext v i
    exact (retained_iff (d:=fun _ : ι ↦ axis (L.primes (Subtype.val (show ↥X.t from v))).val (hcb v)) (hb v)
      (OrdinaryGroup.component (frames X) hb v x)).mp (hx v (Set.mem_univ _)) i
  intro hx v _
  exact (retained_iff (d:=fun _ : ι ↦ axis (L.primes (Subtype.val (show ↥X.t from v))).val (hcb v)) (hb v)
    (OrdinaryGroup.component (frames X) hb v x)).mpr (fun i ↦ congrFun (congrFun hx v) i)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.integralShape_deeper
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.integralShape_kernel



end


-- AnyDepthUnits
section





/-! # All local unit depths on the given adelic realization -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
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
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)

abbrev toLocal (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X) (Ω : Type u) [CommGroup Ω]
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a) :
    GroupOf X.WeightIndex (p^a) × Ω →* UnitDelta X m × Ω :=
  (weightToUnits D₁ r hc hp ha).prodMap (MonoidHom.id Ω)

theorem toLocal_onto : Function.Surjective (toLocal D₁ r Ω hc hp ha) :=
  fixed_surjective (weightToUnits_onto D₁ r hc hp ha)

theorem CartanAt.unit_level [Finite Ω] (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha)) :
    ∃ U : Subgroup D.H, D.At B.site.P U ∧
      (∀ g : D.H, g ∈ U ↔
        ∃ (x : allFactors (lower X ht).K) (y : V),
          c.proj g = x.val ∧ g = y.val ∧
          (∀ v j, ∃ ζ : (localRing X v)ˣ, IsOfFinOrder ζ ∧ π (L.primes v).val ^ m v ∣
            ((unitsCopy (L.primes v).val).symm (readUnits X ht x v j)).val - ζ.val) ∧
          ψ y = 1) ∧
      ∀ (u : J.U) (x : allFactors (lower X ht).K) (y : V),
        c.proj u.val = x.val → u.val = y.val → ∀ a : A,
          B.site.P.π (D.translate u.val a) =
            ((reduceUnits X m (readUnits X ht x))⁻¹, ψ y) • B.site.P.π a := by
  obtain ⟨U,hU,eqn,action⟩ := d.matrix_level (weightToUnits D₁ r hc hp ha)
    (reduceUnits X m) (weightToUnits_matrix D₁ r hc hp ha h ht) B
  exact ⟨U,hU,fun g ↦ by simpa only [reduceUnits_one] using eqn g,action⟩

theorem CartanAt.unit_cut [Finite Y] {Ξ : Type u} [CommGroup Ξ] [MulAction Ξ Z]
    {T' : Site R O Ξ Z} {s : Ξ →* GroupOf X.WeightIndex (p^a) × Ω}
    (_d : CartanAt ψ h ht J) (B : Link Sy T' s) :
    Nonempty (Cut Sy (toLocal D₁ r Ω hc hp ha)) :=
  J.cut_from_link B _ (toLocal_onto hc hp ha)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_level
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_cut

end


-- AnyUnitDepths
section



/-! # The adelic level and the change of lower depth for a fixed diagonal -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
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
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)


theorem CartanAt.unit_refineAt (d : CartanAt ψ h ht J) (hmt : ∀ v, m v ≤ t v) :
    kernelGroup ((toLocal D₁ r Ω hc hp ha).comp J.η) =
      c.refineAt (kernelGroup ψ) (allFactors (integralShape X ht hmt).K) := by
  ext g
  rw [toLocal,d.matrix_cut (weightToUnits D₁ r hc hp ha) (reduceUnits X m)
    (weightToUnits_matrix D₁ r hc hp ha h ht)]
  constructor
  · rintro ⟨x,y,hx,rfl,hk,hy⟩
    refine ⟨kernel_mem y hy,?_⟩
    change c.proj y.val ∈ allFactors (integralShape X ht hmt).K
    rw [hx]
    exact (integralShape_kernel ht hmt x).mpr hk
  rintro ⟨⟨y,hy,rfl⟩,hx⟩
  let x : allFactors (lower X ht).K := ⟨c.proj y.val,integralShape_le ht hmt hx⟩
  exact ⟨x,y,rfl,rfl,(integralShape_kernel ht hmt x).mp hx,hy⟩

theorem CartanAt.unit_adelic [Finite Ω] (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha)) (hmt : ∀ v, m v ≤ t v) :
    D.At B.site.P (c.refineAt (kernelGroup ψ) (allFactors (integralShape X ht hmt).K)) := by
  letI : Finite (UnitDelta X m) := finite_unitDelta m
  rw [← d.unit_refineAt hc hp ha hmt]
  exact B.at_kernel J

variable {b' : X.t → ℕ} {P : Adeles.Level A Z}
    {K₀ : Subgroup (primary X).GroupAt} {F : Subgroup D.H}

theorem CartanAt.unit_depths [Finite Ω] (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha))
    (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v) (hbt : ∀ v, b' v ≤ t v)
    (hol : D.At P (c.refineAt (kernelGroup ψ) (allFactors (integralShape X hb hmb).K)))
    (hbox : Box c (kernelGroup ψ) K₀ F)
    (hle : allFactors (integralShape X hb hmb).K ≤ K₀)
    (hg : ∀ i j, SphericalBox c (kernelGroup ψ) (R.good i j)) :
    Grid.Depths (integralShape X ht (fun v ↦ (hmb v).trans (hbt v))) R P B.site.P := by
  let hmt := fun v ↦ (hmb v).trans (hbt v)
  have e := integralShape_deeper hb hmb ht hmt hbt
  have a := d.unit_adelic hc hp ha B hmt
  exact (show Raised c (integralShape X ht hmt) R P B.site.P
      (c.refineAt (kernelGroup ψ) (allFactors (integralShape X ht hmt).K)) from
    ⟨_,_,F,hol,a,e,hbox.narrow hle,hbox.narrow (e.inclusion.trans hle),
      fun i j ↦ spherical_refine (hg i j)⟩).depths

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_refineAt
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_depths

end


-- AnyUnitAway
section



/-! # Uniform product conditions for all three away characters -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {j : ℕ}
variable
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
variable {Δ : Type u} [CommGroup Δ] (δ : Panel.iw W₁ ι →* Δ)


structure AwayAt (c : T₀.Part (primary X).GroupAt) (W : (primary X).Shape)
    (R : Representatives A I₀) (N : Subgroup T₀.H) : Prop where
  bounded : ∃ U : Subgroup T₀.H, IsCompact (U : Set T₀.H) ∧ N ≤ U
  primary : ∃ F, Box c N (allFactors W.K) F
  good : ∀ i j, SphericalBox c N (R.good i j)

theorem oldOnly_kernel :
    kernelGroup (oldOnly B C) = o.refineAt U₀ (kernelGroup (C.levels ι).oldMap) := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    let y : Panel.iw W ι := ⟨o.proj u.val,B.old.exit _ u.prop⟩
    have h : ((C.levels ι).oldMap y)⁻¹ = 1 := hu
    exact ⟨u.prop,kernel_mem y (inv_eq_one.mp h)⟩
  rintro x ⟨hx,y,hy,he⟩
  let z : Panel.iw W ι := ⟨o.proj x,B.old.exit _ hx⟩
  have hz : y = z := Subtype.ext he
  refine kernel_mem (χ:=oldOnly B C) ⟨x,hx⟩ ?_
  change ((C.levels ι).oldMap z)⁻¹ = 1
  rw [← hz,show (C.levels ι).oldMap y = 1 from hy,inv_one]

theorem away_kernels :
    kernelGroup (awayWith B C δ) =
      q.refineAt (kernelGroup (oldOnly B C)) (kernelGroup δ) ∧
    kernelGroup (oldIwahori B C) =
      q.refineAt (kernelGroup (oldOnly B C)) (Panel.iw W₁ ι) :=
  ⟨AnyAux.kernel (e:=q) (χ:=oldOnly B C) (δ:=δ) (m:=MulEquiv.refl _),
   AnyAux.forget_kernel (e:=q) (χ:=oldOnly B C) (K:=Panel.iw W₁ ι)⟩

theorem away_three :
    AwayAt c₀ w₀ R₀ (kernelGroup (awayWith B C δ)) ∧
    AwayAt c₀ w₀ R₀ (kernelGroup (oldIwahori B C)) ∧
    AwayAt c₀ w₀ R₀ (kernelGroup (oldOnly B C)) := by
  let N := o.refineAt U₀ (kernelGroup (C.levels ι).oldMap)
  have hbox := (box_of_isolates B.ordinary).refineAway B.fc (kernelGroup (C.levels ι).oldMap)
  have hs : ∀ i j, SphericalOutside q c₀ N (R₀.good i j) := by
    intro i j
    obtain ⟨E,g,m,d,H,a,he,hc,hf,hk,ha⟩ := B.good i j
    exact ⟨E,g,m,d,H,_,a,hc,he,(box_of_isolates hk).refineAway hf _,ha⟩
  have hq (Z : Subgroup (Panel.ProductGroup W₁ ι)) :
      AwayAt c₀ w₀ R₀ (q.refineAt N Z) :=
    ⟨⟨U₀,B.base.compact,fun _ hx ↦ hx.1.1⟩,⟨_,hbox.refineAway B.ec Z⟩,
      fun i j ↦ (hs i j).narrow Z⟩
  rw [(away_kernels B C δ).1,(away_kernels B C δ).2,oldOnly_kernel B C]
  exact ⟨hq _,hq _,⟨⟨U₀,B.base.compact,inf_le_left⟩,⟨_,hbox⟩,fun i j ↦ (hs i j).original⟩⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.away_three


end


-- AnyUnitOrbit
section



/-! # Shallow double cosets with no freeness hypothesis on their stabilizers -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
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
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)


variable {b' : X.t → ℕ} {hs : ∀ v, 0 < s v}
open BUFM.Control.FixedDepth.AnyAux

abbrev ordinaryGroupAt (c : D.Part (primary X).GroupAt) (ψ : V →* Ω)
    (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v) :=
  c.refineAt (kernelGroup ψ) (allFactors (integralShape X hb hmb).K)

theorem CartanAt.unit_orbit [Finite Ω] (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha))
    (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v) (hbt : ∀ v, b' v ≤ t v)
    (hsb : ∀ v, s v ≤ b' v) (away : AwayAt c (lower X hs) R (kernelGroup ψ)) :
    D.At (projection D (ordinaryGroupAt c ψ hb hmb)) (ordinaryGroupAt c ψ hb hmb) ∧
    Grid.Depths (integralShape X ht (fun v ↦ (hmb v).trans (hbt v))) R
      (projection D (ordinaryGroupAt c ψ hb hmb)) B.site.P := by
  letI := D.act
  let hmt := fun v ↦ (hmb v).trans (hbt v)
  let H := ordinaryGroupAt c ψ hb hmb
  have e := integralShape_deeper hb hmb ht hmt hbt
  have a := d.unit_adelic hc hp ha B hmt
  have le : ordinaryGroupAt c ψ ht hmt ≤ H := fun _ hz ↦ ⟨hz.1,e.inclusion hz.2⟩
  have ho : IsOpen (H : Set D.H) := Subgroup.isOpen_mono le a.opn
  obtain ⟨U,hU,hk⟩ := away.bounded
  have hcmp := hU.of_isClosed_subset (H.isClosed_of_isOpen ho) (show H ≤ U from
    fun _ hz ↦ hk hz.1)
  have atH : D.At (projection D H) H := At.from_cosets H ho hcmp
  obtain ⟨F,hF⟩ := away.primary
  exact ⟨atH,d.unit_depths hc hp ha B hb hmb hbt atH hF
    ((integralShape_le hb hmb).trans (deeper (frames X) hs hb hsb).inclusion) away.good⟩

include hc hp ha D₁ r in
theorem toLocal_primary (hΩ : IsPGroup p Ω) : IsPGroup p (UnitDelta X m × Ω) := by
  intro z
  obtain ⟨x,rfl⟩ := toLocal_onto (D₁:=D₁) (r:=r) (Ω:=Ω) hc hp ha z
  have hG : IsPGroup p (GroupOf X.WeightIndex (p^a) × Ω) :=
    Cover.power_product Cover.power_diagonal hΩ
  obtain ⟨i,hi⟩ := hG x
  exact ⟨i,by rw [← map_pow,hi,map_one]⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_orbit
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.toLocal_primary

end


-- AnyUnitTransport
section


/-! # The exact pullback assertion on localized functions -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Γ X Y A I : Type u} [CommRing O] [CommGroup Γ]
    [Finite Γ] [MulAction Γ Y]
    {R : Representatives A I}
    [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]

open Shallow
/-- The deep site and the shallow set are specified in advance.
The action on shallow functions is computed by translation.
The isomorphism is pullback along the natural map of double coset sets. -/
def AtShallow (L : GoodLabels I O) (T : Site R O Γ Y) (P : Level A X) : Prop :=
  ∃ (_ : Fintype X) (_ : DecidableEq X) (_ : MulAction Γ X)
      (H : RawHecke I O (X → O)) (_ : Formulas R P H) (v : Y → X)
      (_ : P.Compatible T.P v) (_ : Module (MonoidAlgebra O Γ) (functions H L)),
    (∀ g : Γ, ∀ y, v (g • y) = g • v y) ∧
    IsScalarTower O (MonoidAlgebra O Γ) (functions H L) ∧
    (∀ (g : Γ) (x : functions H L), (of O Γ g • x).val = shift g x.val) ∧
    Module.Finite (MonoidAlgebra O Γ) (functions H L) ∧
    Module.Free (MonoidAlgebra O Γ) (functions H L) ∧
    ∃ E : functions H L ≃ₗ[MonoidAlgebra O Γ] T.M L,
      ∀ x, T.values L (E x) = pull O v x.val

theorem atShallow_of_depths {C : Grid.{u}} [Fintype C.V] [MulAction C.GroupAt A]
    {W' : C.Shape} (L : GoodLabels I O) (T : Site R O Γ Y) (P : Level A X)
    [Finite X] (reps : Lists (allFactors C.N) C.s R.positive)
    (d : Grid.Depths W' R P T.P)
    (ha : ∃ _ : MulAction Γ X, ∀ g : Γ, ∃ z : A → A, (∀ x, P.π (z x) = g • P.π x) ∧
      (∀ x, T.P.π (z x) = g • T.P.π x))
    (hm : Module.Finite (MonoidAlgebra O Γ) (T.M L))
    (hf : Module.Free (MonoidAlgebra O Γ) (T.M L)) :
    AtShallow L T P := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨act,h⟩ := ha
  obtain ⟨H,g,v,hv,m,e⟩ := of_depths L reps d h hm hf
  exact ⟨inferInstance,inferInstance,act,H,g,v,hv,m,equivariant hv h,e⟩

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.atShallow_of_depths

end
