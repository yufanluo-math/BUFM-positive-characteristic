import CoreBatch10534
import CoreBatch10535
import CoreBatch10530
import CoreBatch10527
import AnyGlobalTowers
import CoreBatch10238
import CoreBatch10551
import CoreBatch10425
import CoreBatch10372
import CoreBatch00735
import CoreBatch00290


-- AnyActualChoices
section




/-! # One choice of all adelic levels before the depth sequence is specified -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [TopologicalSpace F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p}
    {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    [CharZero F] [IsAlgClosed F] {W' : T₀.SmoothPieces F}
open scoped Classical
attribute [local instance] gridAct productAct
open BUFM.Control.FixedDepth BUFM.PositiveBG.PlaceRing.UnitLevel
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


attribute [local instance] finite_unitDelta

/-- One family of sites, links, Cartan characters and congruence cuts
works simultaneously for every cofinal chain and every choice of power
layers above that chain. -/
def ActualLimit (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} (ψ : V →* Δ)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (P : ∀ i, Adeles.Level A (Y i))
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i),
      (∀ i, (Q i).P = P i) ∧
      ∃ D : ∀ i, Ray T₀ c₀ (Q i),
      (∀ i, CartanAt ψ (h i) (ht i) (D i)) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.Coordinates.full Δ e) ∧
        ∃ U : ∀ i (b : X.t → ℕ) (hi : ∀ v, b v ≤ i),
          Cut (Q i) ((weightToUnits D₁ r hc hover hi).prodMap (MonoidHom.id Δ)),
          (∀ i (b : X.t → ℕ) (hi : ∀ v, b v ≤ i),
            let B := U i b hi
            Evaluates (Δ:=fun j ↦ GroupOf X.WeightIndex (p^j) × Δ)
              (X:=Y) L₀ Q
              (BUFM.InverseBases.GroupRing.fixed (G:=fun j ↦ GroupOf X.WeightIndex (p^j)) D₀.D Δ π)
              (fun j ↦ (B' j).transition L₀)
              (BUFM.InverseBases.Coordinates.full Δ e) i B ∧
            ∃ W : Subgroup T₀.H, T₀.At B.site.P W ∧
              (∀ g : T₀.H, g ∈ W ↔
                ∃ (x : allFactors (lower X (ht i)).K) (y : V),
                  c₀.proj g = x.val ∧ g = y.val ∧
                  (∀ v j, ∃ ζ : (localRing X v)ˣ, IsOfFinOrder ζ ∧
                    PlaceRing.π (L.primes v).val ^ b v ∣
                      ((unitsCopy (L.primes v).val).symm (readUnits X (ht i) x v j)).val - ζ.val) ∧
                  ψ y = 1) ∧
              ∀ (u : (D i).U) (x : allFactors (lower X (ht i)).K) (y : V),
                c₀.proj u.val = x.val → u.val = y.val → ∀ a : A,
                  B.site.P.π (T₀.translate u.val a) =
                    ((reduceUnits X b (readUnits X (ht i) x))⁻¹, ψ y) • B.site.P.π a) ∧
          ∀ (c : ℕ → X.t → ℕ) (hstep : ∀ j v, c j v ≤ c (j+1) v),
            (∀ n : ℕ, ∃ j, ∀ v, n ≤ c j v) →
            ∀ (i : ℕ → ℕ) (hi : ∀ j v, c j v ≤ i j),
              ActualChain (Δ:=Δ) (Y:=Y) D₁ r hc hover L₀ Q B'
                (e:=BUFM.InverseBases.Coordinates.full Δ e) hstep hi
                (fun j ↦ U (i j) (c j) (hi j))

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- AnyActualSelect
section


/-! # Choosing the bounding power layers over a given congruence sequence -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [TopologicalSpace F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p}
    {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    [CharZero F] [IsAlgClosed F] {W' : T₀.SmoothPieces F}
open scoped Classical
attribute [local instance] gridAct productAct
open BUFM.Control.FixedDepth BUFM.PositiveBG.PlaceRing.UnitLevel
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


attribute [local instance] finite_unitDelta

/-- The finite set of p-adic places permits unrelated upper bounds
on the power layers at different steps. -/
theorem select_power_layers {V : Type u} [Finite V] (c : ℕ → V → ℕ) (b : ℕ → ℕ) :
    ∃ i : ℕ → ℕ, (∀ j, b j ≤ i j) ∧ ∀ j v, c j v ≤ i j := by
  choose d hd using fun j ↦ (Set.finite_range (c j)).bddAbove
  exact ⟨fun j ↦ max (b j) (d j),fun _ ↦ le_max_left _ _,
    fun j v ↦ (hd j (Set.mem_range_self v)).trans (le_max_right _ _)⟩

theorem ActualLimit.along {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} {ψ : V →* Δ}
    {r : LocalUnits X} {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v}
    {h : ∀ i, DeepAxes D₁ i r (t i)} {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P : ∀ i, Adeles.Level A (Y i)}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}
    (a : ActualLimit (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P hc hover)
    (c : ℕ → X.t → ℕ) (hstep : ∀ j v, c j v ≤ c (j+1) v)
    (hdeep : ∀ n : ℕ, ∃ j, ∀ v, n ≤ c j v) (b : ℕ → ℕ) :
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i),
      (∀ i, (Q i).P = P i) ∧
      ∃ D : ∀ i, Ray T₀ c₀ (Q i),
      (∀ i, CartanAt ψ (h i) (ht i) (D i)) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.Coordinates.full Δ e) ∧
        ∃ (i : ℕ → ℕ) (_ : ∀ j, b j ≤ i j) (hi : ∀ j v, c j v ≤ i j)
          (U : ∀ j, Cut (Q (i j))
            ((weightToUnits D₁ r hc hover (hi j)).prodMap (MonoidHom.id Δ))),
          (∀ j, ∃ W : Subgroup T₀.H, T₀.At (U j).site.P W ∧
            (∀ g : T₀.H, g ∈ W ↔
              ∃ (x : allFactors (lower X (ht (i j))).K) (y : V),
                c₀.proj g = x.val ∧ g = y.val ∧
                (∀ v k, ∃ ζ : (localRing X v)ˣ, IsOfFinOrder ζ ∧
                  PlaceRing.π (L.primes v).val ^ c j v ∣
                    ((unitsCopy (L.primes v).val).symm (readUnits X (ht (i j)) x v k)).val - ζ.val) ∧
                ψ y = 1) ∧
            ∀ (u : (D (i j)).U) (x : allFactors (lower X (ht (i j))).K) (y : V),
              c₀.proj u.val = x.val → u.val = y.val → ∀ a : A,
                (U j).site.P.π (T₀.translate u.val a) =
                  ((reduceUnits X (c j) (readUnits X (ht (i j)) x))⁻¹, ψ y) • (U j).site.P.π a) ∧
          ActualChain (Δ:=Δ) (Y:=Y) D₁ r hc hover L₀ Q B'
            (e:=BUFM.InverseBases.Coordinates.full Δ e) hstep hi U := by
  obtain ⟨Q,hQ,D,hd,B',H,U,hu,hall⟩ := a
  obtain ⟨i,hb,hi⟩ := select_power_layers c b
  exact ⟨Q,hQ,D,hd,B',H,i,hb,hi,fun j ↦ U (i j) (c j) (hi j),
    fun j ↦ (hu (i j) (c j) (hi j)).2,hall c hstep hdeep i hi⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ActualLimit.along

end


-- AnyChainLimit
section



/-! # The inverse limit over the actual local congruence quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1800000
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

local instance finiteAt (t : X.t → ℕ) : Finite (UnitDelta X t) := finite_unitDelta t

/-- A cofinal sequence may have different depths at different primes.
There is no monotonicity requirement on the chosen power layers.
The isomorphism carries sections to their actual sums on the quotient. -/
theorem unit_inverse_limit
    (H : Over (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
      (M:=fun a ↦ (S₁ a).M L₀) (GroupRing.fixed (G:=fun a ↦ GroupOf X.WeightIndex (p^a)) O Δ
        (fun a ↦ BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ a))))
      (fun a ↦ (D a).transition L₀) e)
    (hstep : ∀ j v, c j v ≤ c (j+1) v)
    (hdeep : ∀ n : ℕ, ∃ j, ∀ v, n ≤ c j v)
    (hi : ∀ j v, c j v ≤ i j)
    (U : ∀ j, Cut (S₁ (i j)) ((weightToUnits D₁ r hc hp (hi j)).prodMap (MonoidHom.id Δ))) :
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
         ∃ Φ : Z ≃ₗ[W] Z', ∀ x j, (Φ x).1 j = (U j).sum L₀ (x.1 (i j))) :=
  InverseBases.Over.from_sums
    (R:=fun a ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^a) × Δ))
    (M:=fun a ↦ (S₁ a).M L₀) (φ:=powerTransitions X Δ)
    (f:=fun a ↦ (D a).transition L₀) (e:=e)
    (S:=fun j ↦ MonoidAlgebra O (UnitDelta X (c j) × Δ))
    (N:=fun j ↦ (U j).site.M L₀) H
    (unitTower O Δ hstep) (unitBeta D₁ r hc hp e hi)
    (fun j x ↦ (U j).sum L₀ (x.1 (i j)))
    (fun j z ↦ Cut.IsFibreSum L₀ ((lowerUnits (hstep j)).prodMap (MonoidHom.id Δ))
      (U (j+1)) (U j) z)
    (unitTower_cofinal D₁ r hc hp e hi hstep hdeep)
    (unit_sums D₁ r hc hp L₀ S₁ D H hstep hi U)
    (unit_projection D₁ r hc hp L₀ S₁ D H hi U)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_inverse_limit


end


-- AnyActualLimit
section



/-! # Actual inverse limits over all cofinal sequences of local congruence depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [TopologicalSpace F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p}
    {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    [CharZero F] [IsAlgClosed F] {W' : T₀.SmoothPieces F}
open scoped Classical
attribute [local instance] gridAct productAct
open BUFM.Control.FixedDepth BUFM.PositiveBG.PlaceRing.UnitLevel
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


attribute [local instance] finite_unitDelta

/-- One system of rays and intermediate sites, independent of the
cofinal sequence, gives the actual inverse limit for every choice of
congruence depths. All power-layer choices use the same system. -/
theorem AtUnits.actual_limit {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} {ψ : V →* Δ}
    {r : LocalUnits X} {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v}
    {h : ∀ i, DeepAxes D₁ i r (t i)} {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P : ∀ i, Adeles.Level A (Y i)}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}
    (a : AtUnits (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P hc hover) :
    ActualLimit (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P hc hover := by
  obtain ⟨Q,hQ,hD,B',H,hB⟩ := a
  choose D hd using hD
  choose U hu using fun (i : ℕ) (b : X.t → ℕ) (hi : ∀ v, b v ≤ i) ↦
    hB i (D i) (hd i) b hi
  refine ⟨Q,hQ,D,hd,B',H,U,?_,?_⟩
  · intro i b hi
    exact ⟨(hu i b hi).1,(hd i).unit_level hc hover hi (U i b hi)⟩
  intro c hstep hdeep i hi
  exact unit_inverse_limit (Δ:=Δ) (Y:=Y)
    (e:=BUFM.InverseBases.Coordinates.full Δ e) D₁ r hc hover L₀ Q B'
    H hstep hdeep hi (fun j ↦ U (i j) (c j) (hi j))

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtUnits.actual_limit

end


-- AnyAuxOrbitLimit
section



/-! # Passage from the orbit tower to all actual diagonal congruence limits -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {χ : ∀ i, U i →* GroupOf X.WeightIndex (p^i) × Ω}

def OrbitLimit (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) (ψ : V →* Ω)
    (N : ℕ → Subgroup T₀.H)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) : Prop :=
  ∃ (l : ∀ i, T₀.At (projection T₀ (N i)) (N i))
    (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i))),
    letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (l i).finite
    letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
    ActualLimit (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ Orbit T₀ (N i))
      e ψ r ht h L₀ (fun i ↦ projection T₀ (N i)) hc hover

theorem OrbitTower.limit (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hp : IsPGroup p Ω)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (l : OrbitTower (R₀:=R₀) (c₀:=c₀) ψ N r ht h L₀) :
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover ψ N r ht h L₀ := by
  obtain ⟨hl,act,hs⟩ := l
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  refine ⟨hl,act,?_⟩
  exact (((hs.as_series e hp).all_quotients reps).at_units hc hover).actual_limit

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.OrbitTower.limit

end


-- AnyAuxLimits
section



/-! # Three limits for a fixed auxiliary quotient with one set of weight parameters -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

def AuxiliaryLimits (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (awayWith B C δ)
      (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldIwahori B C)
      (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldOnly B C) N r ht h L₀

theorem AuxiliaryTowers.limits (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hp : IsPGroup p Δ)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (l : AuxiliaryTowers B C δ D₁ r L₀) :
    AuxiliaryLimits B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,hY,hX,hL⟩ := l
  have ho : IsPGroup p (oldGroup X j) := Cover.power_diagonal
  exact ⟨t,ht,h,hstart,hpow,hle,hY.limit e hc hover (Cover.power_product ho hp) reps,
    hX.limit e hc hover ho reps,hL.limit e hc hover ho reps⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AuxiliaryTowers.limits

end


-- AnyGlobalLimits
section




/-! # Ordinary limits at every disjoint split support on the same definite space -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) {D₀ : Curves.Valuation.{u} p} {X : FullSpace L p b₀ ι D₀.D}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    [Algebra D₀.D F] [CharZero F]
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
    {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    {V₀ : Set (Place K)} {h : S ⊆ V₀} {Q : Type u} [Fintype Q]
    {W₁ : Q → Panel.Place.{u}} {l : ℕ}
open DefiniteCatalogue
attribute [local instance] act actOld
open scoped Classical

open BUFM.InverseBases

/-- The power series presentation and the local comparisons are fixed
before the support, auxiliary orders, characters and good labels. -/
def SplitControl (D : Roster L ι J) (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    (F : Type u) [Field F] (R₁ : ReciprocitySystem.{u})
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (hj : OldDepth X l) : Prop :=
  ∃ e : MvPowerSeries X.WeightIndex D₀.D ≃+* Coordinates.weights D₀.D X.WeightIndex p,
    (∀ i, Coordinates.Tests ((Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
    ∃ (hc : ∀ v, UnitScalars.Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p),
    ∀ {Q : Type u} [Fintype Q] (v : Q ↪ Place K), (∀ k, v k ∉ S) →
      (∀ k, Completions.SplitAt J (v k)) →
    ∀ {V₀ : Set (Place K)} (h : S ⊆ V₀), Set.range v ⊆ V₀ →
    ∃ (_ : MulAction (Panel.ProductGroup (fun k ↦ panel (v k)) ι) D.A)
      (q : D.model.Part (Panel.ProductGroup (fun k ↦ panel (v k)) ι))
      (P : D.FamilyInputs X sp h F q),
      ∀ a : Q → ℕ, (∀ k, p^(a k+b₀) ∣ Primes.norm (v k) - 1) →
        (∃ δ : ∀ k, (panel (v k)).Kˣ →* Multiplicative (ZMod (p ^ a k)),
          (∀ k, Function.Surjective (δ k)) ∧
          (∀ k x, δ k x = 1 ↔ ∃ y, y ^ (p ^ a k) = x) ∧
          ∀ k x, x^(p^b₀) = 1 → δ k x = 1) ∧
        ∀ δ : ∀ k, (panel (v k)).Kˣ →* Multiplicative (ZMod (p ^ a k)),
          (∀ k, Function.Surjective (δ k)) → ∀ L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D,
          AuxiliaryLimits P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι)
            D₁ (primaryUnits R₁ X) L₀ e hc hover

theorem split_control
    (hA : D.AutomorphicDecomposition A' M) (hC : A'.Classification M j)
    (hN : D'.Normalized) (hι : Function.Injective (algebraMap D₀.D F))
    (R₁ : ReciprocitySystem.{u}) (hj : OldDepth X l) (v₀ : X.t)
    (hx : ExactSupport X) (hr : Ready S₀ τ₀ D₁ κ θ) (hc : ∀ v, UnitScalars.Compared X v) :
    D.SplitControl sp F R₁ D₁ hj := by
  obtain ⟨e,he⟩ := Coordinates.parameters D₀.D X.WeightIndex p
  refine ⟨e,he,hc,hx.1,?_⟩
  intro Q _ v hext hs V₀ h hv
  obtain ⟨act,q,P⟩ := D.at_split_primes X sp hA hC hN h v hext hv hs
  letI := act
  refine ⟨act,q,P,?_⟩
  intro a hd
  have dep := residue_depth v a b₀ hd
  refine ⟨Panel.variable_residue (fun k ↦ panel (v k)) a dep,?_⟩
  intro δ hδ L₀
  have H := P.towers j hι R₁ hj v₀ hx hr a dep δ hδ L₀
  exact AuxiliaryTowers.limits P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ e hc hx.1 Panel.variable_pgroup P.positive H

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.split_control

end


-- AnyGlobalSpectral
section






/-! # Split auxiliary control from the given spectral catalogue -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open UnitScalars UnitScalars.DeepAxes Isobaric Isobaric.Chamber PositiveBG.AtCoefficient Dwork.Hecke Spherical
open TameGeometry Ordinary Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover SinglePlace
open scoped Classical
universe u

variable (D : DefiniteCatalogue.{u})
def everySplitLevel (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ c : Coefficient.Comparison V.D,
      letI := Valued.mk' c.A.valuation
      ∃ A', W.SpectralInputs A' (D.components J ι) R₂ B₀ κ c.j (fun _ e ↦ c.atPrime e) ∧
      ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
        [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
        {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
        Ready S₀ τ₀ D₁ κ θ → ∀ {j : ℕ} (hj : OldDepth (a.space E) j)
          (N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅),
            W.SplitControl (N:=N) (LocalIndices.split hp ha hs) (Coefficient.Closure V.D) R₁ D₁ hj

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem spectral.everySplitLevel {R₂ : LocalWeil.Reciprocity R₁}
    (h :
      ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
        {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
        {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
        {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
        {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
        (J : FieldView K K') {ℓ : ℕ}, ∀ (_ : PositiveField J ρ) (ha : Admissible J S ℓ),
        let W := Definite.standard B L ha ι
        ∀ (_ : ContainsP S p) (B₀ : Primes.Ground L p ρ)
        {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
        ∀ c : Coefficient.Comparison V.D,
          letI := Valued.mk' c.A.valuation
          ∃ A', W.SpectralInputs A' (D.components J ι) R₂ B₀ κ c.j (fun _ e ↦ c.atPrime e)) : D.everySplitLevel R₁ R₂ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht c
  letI := Valued.mk' c.A.valuation
  letI : CharZero (Coefficient.Closure V.D) := c.j.symm.toRingHom.charZero
  obtain ⟨A',hA⟩ := h J hp ha hs B₀ ht c
  refine ⟨A',hA,?_⟩
  intro b l a _ S₀ τ₀ D₁ hr j hj N
  obtain ⟨v₀⟩ := a.distinguished E hs
  exact W.split_control (LocalIndices.split hp ha hs) hA.forms hA.localTypes hA.normalized
    (Coefficient.closure_injective V.D) R₁ hj v₀ (LocalIndices.Roster.exact_support a E) hr hr.compared

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.spectral.everySplitLevel

end


-- AnyAuxParameters
section



/-! # A common system of power-series parameters with its specialization tests -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

theorem AuxiliaryTowers.parameters
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hp : IsPGroup p Δ)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (l : AuxiliaryTowers B C δ D₁ r L₀) :
    ∃ (e : MvPowerSeries X.WeightIndex D₀.D ≃+*
      BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p),
      (∀ i, BUFM.InverseBases.Coordinates.Tests
        ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
      AuxiliaryLimits B C δ D₁ r L₀ e hc hover := by
  obtain ⟨e,he⟩ := BUFM.InverseBases.Coordinates.parameters D₀.D X.WeightIndex p
  exact ⟨e,he,AuxiliaryTowers.limits B C δ D₁ r L₀ e hc hover hp reps l⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AuxiliaryTowers.parameters

end


-- AnyAuxVariableLimits
section



/-! # Ordinary control for independently specified local exponents -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    [Fintype J] [DecidableEq X.s]
    (a : J → ℕ) (δ₁ : ∀ k, (W₁ k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

theorem variable_three_limits
    (hq : ∀ k, p^(a k+b₀) ∣ Nat.card (W₁ k).K - 1)
    (hd : ∀ k, Function.Surjective (δ₁ k))
    (he : EntryTopology q)
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap D₀.D F))
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (d : ∀ H : Subgroup (primary X).GroupAt, AnyAux.LocalModels F T₀
      (q.refineAt (o.refineAt (c₀.refineAt U₀ H) (kernelGroup (C.levels ι).oldMap))
        (kernelGroup (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι))) R₀)
    (hc : ∀ v, Compared X v) :
    ∃ (e : MvPowerSeries X.WeightIndex D₀.D ≃+*
      BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p),
      (∀ i, BUFM.InverseBases.Coordinates.Tests
        ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
      AuxiliaryLimits B C (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι) D₁ r L₀ e hc hb.over := by
  have l := variable_three_levels B C a δ₁ D₁ r L₀ hq hd he hb reps j₀ hι hw d
  exact AuxiliaryTowers.parameters B C _ D₁ r L₀ hc hb.over Panel.variable_pgroup reps l

theorem variable_auxiliary
    (hq : ∀ k, p^(a k+b₀) ∣ Nat.card (W₁ k).K - 1)
    (he : EntryTopology q)
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap D₀.D F))
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (d : ∀ (H : Subgroup (primary X).GroupAt) (V : Subgroup (Panel.ProductGroup W₁ ι)), AnyAux.LocalModels F T₀
      (q.refineAt (o.refineAt (c₀.refineAt U₀ H) (kernelGroup (C.levels ι).oldMap))
        V) R₀)
    (hc : ∀ v, Compared X v) :
    ∃ δ₁ : ∀ k, (W₁ k).Kˣ →* Multiplicative (ZMod (p ^ a k)),
      (∀ k, Function.Surjective (δ₁ k)) ∧
      (∀ k x, δ₁ k x = 1 ↔ ∃ y, y ^ (p ^ a k) = x) ∧
      (∀ k x, x^(p^b₀) = 1 → δ₁ k x = 1) ∧
    ∃ (e : MvPowerSeries X.WeightIndex D₀.D ≃+*
      BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p),
      (∀ i, BUFM.InverseBases.Coordinates.Tests
        ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
      AuxiliaryLimits B C (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι) D₁ r L₀ e hc hb.over := by
  obtain ⟨δ₁,hd,hk,hu⟩ := Panel.variable_residue W₁ a hq
  exact ⟨δ₁,hd,hk,hu,variable_three_limits B C a δ₁ D₁ r L₀ hq hd he hb
    reps j₀ hι hw (fun H ↦ d H _) hc⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_three_limits
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_auxiliary

end


-- AnySplitThree
section




/-! # Ordinary control and the two maps across Q for the same three towers -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 46000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [TopologicalSpace F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p}
    {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    [CharZero F] [IsAlgClosed F] {W' : T₀.SmoothPieces F}
open scoped Classical
attribute [local instance] gridAct productAct
open BUFM.Control.FixedDepth BUFM.PositiveBG.PlaceRing.UnitLevel
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}

attribute [local instance] finite_unitDelta

/-- Choose the three towers once. They give the actual inverse limits and
the split comparison at Q for every simultaneous finite quotient on the
other coordinates. The last clause specializes this to the actual local
unit depths without requiring a separate surjectivity proof. -/
def ThreeLimitsAndSplittings (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (F₁ : Panel.ResidueMaps Z₁ P₁ W₁) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    (v₀ : X.t) (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i))
    (hstart : ∀ i v, s₁ v ≤ t i v) (hr : ∀ i, (h i).Range B₁.chars v₀)
    (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hp : ∀ i, c₀.OpenAt (allFactors (lower X (ht i)).K))
    (htop : ∀ i, c₀.OpenAt (allFactors ((h i).level (ht i)).K))
    (ha : o.OpenAt (kernelGroup (B₁.chars.levels ι).oldMap))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι)))
    (Z : ∀ i, ((h i).build (ht i) B B₁.chars F₁ deep (hr i) hf
      (deeper (frames X) hs₁ (ht i) (hstart i)) (hp i) (htop i) ha hq hi hk).Realization),
    (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    ∀ hc : ∀ v, Compared X v,
    (letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
     letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
     letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
     ActualLimit e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).Y)
       (oldAndAux B B₁.chars F₁) r ht h L₀ (fun i ↦ (Z i).QY) hc (hr 0).over) ∧
    (letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     ActualLimit e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).X)
       (oldIwahori B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QX) hc (hr 0).over) ∧
    (letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     ActualLimit e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).L)
       (oldOnly B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QL) hc (hr 0).over) ∧
    (letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
     letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     ∀ (i : ℕ)
       (SY : Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
         GroupOf (J × ι) (p^(2*l))) (Z i).Y)
       (SX : Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × oldGroup X j) (Z i).X)
       (SL : Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × oldGroup X j) (Z i).L),
       SY.P = (Z i).QY → SX.P = (Z i).QX → SL.P = (Z i).QL →
       (∀ {Γ : Type u} [CommGroup Γ] [Finite Γ]
          {π : (GroupOf X.WeightIndex (p^i) × oldGroup X j) →* Γ},
          Function.Surjective π → ∀ (U : Cut SL π) (V : Cut SX π),
          Cut.AcrossQuotient L₀ U V ((Z i).levels.panel hs).level.fibres) ∧
       (∀ (c : X.t → ℕ) (hi : ∀ v, c v ≤ i)
          (U : Cut SL (toLocal (a:=i) (m:=c) D₁ r (oldGroup X j) hc (hr 0).over hi))
          (V : Cut SX (toLocal (a:=i) (m:=c) D₁ r (oldGroup X j) hc (hr 0).over hi)),
          Cut.AcrossQuotient (Γ:=UnitDelta X c × oldGroup X j) L₀ U V ((Z i).levels.panel hs).level.fibres))

theorem ThreeCongruences.splittings
    {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1}
    {hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive}
    (H : ThreeCongruences e D₁ r B B₁ F₁ L₀ v₀ deep hs) :
    ThreeLimitsAndSplittings e D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  obtain ⟨t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,hall⟩ := H
  refine ⟨t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,?_⟩
  intro hc
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
      GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
  letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
  letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
  letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
  letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
  obtain ⟨aY,aX,aL⟩ := hall hc
  refine ⟨AtUnits.actual_limit aY,AtUnits.actual_limit aX,AtUnits.actual_limit aL,?_⟩
  intro i SY SX SL hy hx hl
  constructor
  · intro Γ _ _ π hπ U V
    exact (Z i).at_cuts hs L₀ SY hy hx hl U V hπ
  intro c hi U V
  exact (Z i).at_cuts hs L₀ SY hy hx hl U V (toLocal_onto hc (hr 0).over hi)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ThreeCongruences.splittings

end


-- AnyLowerActions
section




/-! # One translation lifting the two unit actions at unequal triangular depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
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
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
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
variable {m b : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)

/-- The reduced diagonal entries already multiply correctly at the
shallower depth. No choice of representatives enters their definition. -/
def unitRead (X : Catalogue.FullSpace L p b₀ ι O) {m b : X.t → ℕ}
    (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v) :
    allFactors (lower X hb).K →* UnitDelta X m where
  toFun x := reduceUnits X m (readUnits X hb x)
  map_one' := by
    funext v i
    exact map_one ((atEntry (axis (L.primes v).val (hmb v)) (hb v) i).comp
      (OrdinaryGroup.component (frames X) hb v))
  map_mul' x y := by
    funext v i
    exact map_mul ((atEntry (axis (L.primes v).val (hmb v)) (hb v) i).comp
      (OrdinaryGroup.component (frames X) hb v)) x y

section
variable {G Ξ : Type u} [Group G] [CommGroup Ξ] [MulAction G A]
    {K₁ : Subgroup G}

theorem normalizes_kernel_char (ξ : K₁ →* Ξ) (u : K₁) :
    u.val ∈ (kernelGroup ξ).normalizer := by
  have conj (t : K₁) (x : G) (hx : x ∈ kernelGroup ξ) :
      t.val*x*t.val⁻¹ ∈ kernelGroup ξ := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact kernel_mem (t*v*t⁻¹) (by rw [map_mul,map_mul,show ξ v = 1 from hv,
      mul_one,map_inv,mul_inv_cancel])
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨conj u g,fun h ↦ ?_⟩
  simpa only [Subgroup.coe_inv,inv_inv,← mul_assoc,inv_mul_cancel_left,
    inv_mul_cancel,one_mul,inv_mul_cancel_right] using conj u⁻¹ _ h

theorem normalizes_refinement (e : D.Part G) (ψ : V →* Ω) (ξ : K₁ →* Ξ)
    (u : V) (hu : e.proj u.val ∈ K₁) :
    u.val ∈ (e.refineAt (kernelGroup ψ) (kernelGroup ξ)).normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  change t ∈ kernelGroup ψ ∧ e.proj t ∈ kernelGroup ξ ↔
    u.val * t * u.val⁻¹ ∈ kernelGroup ψ ∧ e.proj (u.val*t*u.val⁻¹) ∈ kernelGroup ξ
  rw [← Subgroup.mem_normalizer_iff.mp (normalizes_kernel_char ψ u) t,map_mul,map_mul,map_inv]
  exact and_congr_right' (Subgroup.mem_normalizer_iff.mp
    (normalizes_kernel_char ξ ⟨e.proj u.val,hu⟩) (e.proj t))

end

omit [DecidableEq X.WeightIndex] in
theorem unitRead_kernel (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v) :
    allFactors (integralShape X hb hmb).K = kernelGroup (unitRead X hb hmb) := by
  apply le_antisymm
  · intro x hx
    let u : allFactors (lower X hb).K := ⟨x,integralShape_le hb hmb hx⟩
    exact kernel_mem (χ:=unitRead X hb hmb) u ((integralShape_kernel hb hmb u).mp hx)
  rintro _ ⟨u,hu,rfl⟩
  exact (integralShape_kernel hb hmb u).mpr hu

theorem CartanAt.unit_actions (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha))
    (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v) (hbt : ∀ v, b v ≤ t v)
    {P : Adeles.Level A Z}
    (hol : D.At P (c.refineAt (kernelGroup ψ) (allFactors (integralShape X hb hmb).K))) :
    ∃ _ : MulAction (UnitDelta X m × Ω) Z, ∀ g : UnitDelta X m × Ω, ∃ z : A → A,
      (∀ x, P.π (z x) = g • P.π x) ∧ (∀ x, B.site.P.π (z x) = g • B.site.P.π x) := by
  have hn (u : J.U) : u.val ∈
      (c.refineAt (kernelGroup ψ) (allFactors (integralShape X hb hmb).K)).normalizer := by
    rw [unitRead_kernel hb hmb]
    have hu := (show J.U ≤ c.refineAt V (allFactors (lower X ht).K) from le_of_eq d.base) u.prop
    exact normalizes_refinement c ψ (unitRead X hb hmb) ⟨u.val,hu.1⟩
      ((deeper (frames X) hb ht hbt).inclusion hu.2)
  have hk (u : J.U) (he : ((toLocal D₁ r Ω hc hp ha).comp J.η) u = 1) :
      u.val ∈ c.refineAt (kernelGroup ψ) (allFactors (integralShape X hb hmb).K) := by
    have ht' := (d.matrix_cut (weightToUnits D₁ r hc hp ha) (reduceUnits X m)
      (weightToUnits_matrix D₁ r hc hp ha h ht) u.val).mp (kernel_mem u he)
    obtain ⟨x,y,hx,hy,ht₁,ht₂⟩ := ht'
    refine ⟨hy.symm ▸ kernel_mem y ht₂,?_⟩
    change c.proj u.val ∈ allFactors (integralShape X hb hmb).K
    rw [hx]
    let hmt := fun v ↦ (hmb v).trans (hbt v)
    exact (integralShape_deeper hb hmb ht hmt hbt).inclusion
      ((integralShape_kernel ht hmt x).mpr ht₁)
  have onto : Function.Surjective ((toLocal D₁ r Ω hc hp ha).comp J.η) :=
    (toLocal_onto hc hp ha).comp J.onto
  obtain ⟨act,hact⟩ := hol.factor_action J.U.subtype _ onto hn hk
  refine ⟨act,?_⟩
  intro g
  obtain ⟨u,rfl⟩ := onto g
  exact ⟨D.translate u.val,hact u,B.acts J u⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_actions

end
