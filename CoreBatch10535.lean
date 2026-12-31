import CoreBatch10508
import CoreBatch10498
import AnyWeightLevels
import CoreBatch10341
import CoreBatch00287
import CoreBatch10355
import CoreBatch10372


-- AnyUnits
section




/-! # Local congruence levels and the inverse diagonal action -/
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

def AtUnits (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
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
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt ψ (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.Coordinates.full Δ e) ∧
        ∀ (i : ℕ) (D : Ray T₀ c₀ (Q i)), CartanAt ψ (h i) (ht i) D →
        ∀ (c : X.t → ℕ) (hi : ∀ v, c v ≤ i),
          letI : Finite (UnitDelta X c) := finite_unitDelta c
          let f := weightToUnits D₁ r hc hover hi
          ∃ B : BUFM.Control.FixedDepth.Cut (Q i) (f.prodMap (MonoidHom.id Δ)),
            Evaluates (Δ:=fun j ↦ GroupOf X.WeightIndex (p^j) × Δ)
              (X:=Y) L₀ Q
              (BUFM.InverseBases.GroupRing.fixed (G:=fun j ↦ GroupOf X.WeightIndex (p^j)) D₀.D Δ π)
              (fun j ↦ (B' j).transition L₀)
              (BUFM.InverseBases.Coordinates.full Δ e) i B ∧
            ∃ U : Subgroup T₀.H, T₀.At B.site.P U ∧
              (∀ g : T₀.H, g ∈ U ↔
                ∃ (x : allFactors (lower X (ht i)).K) (y : V),
                  c₀.proj g = x.val ∧ g = y.val ∧
                  reduceUnits X c (readUnits X (ht i) x) = 1 ∧ ψ y = 1) ∧
              ∀ (u : D.U) (x : allFactors (lower X (ht i)).K) (y : V),
                c₀.proj u.val = x.val → u.val = y.val → ∀ a : A,
                  B.site.P.π (T₀.translate u.val a) =
                    ((reduceUnits X c (readUnits X (ht i) x))⁻¹, ψ y) • B.site.P.π a

omit [DecidableEq { x // x ∈ X.s }] in
theorem AtQuotients.at_units {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} {ψ : V →* Δ}
    {r : LocalUnits X} {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v}
    {h : ∀ i, DeepAxes D₁ i r (t i)} {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P : ∀ i, Adeles.Level A (Y i)}
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (a : AtQuotients (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P) :
    AtUnits (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P hc hover := by
  obtain ⟨Q,hQ,d,B',H,hB⟩ := a
  refine ⟨Q,hQ,d,B',H,?_⟩
  intro i D hd c hi
  letI : Finite (UnitDelta X c) := finite_unitDelta c
  let f := weightToUnits D₁ r hc hover hi
  obtain ⟨B,_,hE⟩ := hB i D (UnitDelta X c × Δ) (f.prodMap (MonoidHom.id Δ))
    (fixed_surjective (weightToUnits_onto D₁ r hc hover hi))
  exact ⟨B,hE,hd.matrix_level f (reduceUnits X c)
    (weightToUnits_matrix D₁ r hc hover hi (h i) (ht i)) B⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtQuotients.at_units



end


-- AnyThreeUnits
section


/-! # Simultaneous specialization to all tuples of local congruence depths -/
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
open BUFM.Control.FixedDepth
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}

def ThreeCongruences (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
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
     AtUnits e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).Y)
       (oldAndAux B B₁.chars F₁) r ht h L₀ (fun i ↦ (Z i).QY) hc (hr 0).over) ∧
    (letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     AtUnits e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).X)
       (oldIwahori B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QX) hc (hr 0).over) ∧
    (letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     AtUnits e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).L)
       (oldOnly B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QL) hc (hr 0).over)

theorem AtAuxiliary.congruences
    (hA : AtAuxiliary D₁ r B₀ B₁ c₀ o Z₁ P₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) P₀ At)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    ∃ (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p),
      (∀ i, BUFM.InverseBases.Coordinates.Tests
        ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
    ∃ (W₁ : J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
      (q : T₀.Part (Panel.ProductGroup W₁ ι))
      (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
      (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
        (Panel.iw W ι) U₀ R₀ P₀),
      ThreeCongruences e D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  obtain ⟨e,he,W₁,act,q,F₁,B,U⟩ := hA.all_depths deep hb hs hw hι L₀
  obtain ⟨t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,Y₁,Y₂,Y₃⟩ := U
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
  letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
  letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
  letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
  letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
  refine ⟨e,he,W₁,act,q,F₁,B,t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,?_⟩
  intro hc
  refine ⟨?_,?_,?_⟩
  · exact AtQuotients.at_units hc (hr 0).over Y₁
  · exact AtQuotients.at_units hc (hr 0).over Y₂
  · exact AtQuotients.at_units hc (hr 0).over Y₃
end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.congruences





end


-- AnyMarking
section



/-! # One ordinary control theorem at each Taylor–Wiles marking -/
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
    [CharZero F] [IsAlgClosed F]
open scoped Classical
attribute [local instance] gridAct productAct
variable {Y₀ : Type u}
    {A₀ : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite} {hs : ContainsP S p}
    {N : Marking L p ρ C hS A₀} [DecidableEq N.J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (FixedPlace N)}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {v₀ : X.t} {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}
variable {W' : T₀.SmoothPieces F}

theorem AllAuxiliaries.congruences
    (hall : AllAuxiliaries D₁ r B₀ B₁ c₀ o R₀ θ κ hs z₀ U₀ (lower X hs₁) P₀)
    (hb : PrimaryBase X c₀ o v₀)
    (hl : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (l : ℕ) (hl₀ : 0 < l) (m : ℕ) (hd : AtDepth N m l b₀)
    (L₀ : GoodLabels (GoodIndex ρ (expand S (N.run.y m))) D₀.D) :
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ∃ e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p,
      (∀ i, BUFM.InverseBases.Coordinates.Tests
        ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
      ∃ (W₁ : N.J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
        (q : T₀.Part (Panel.ProductGroup W₁ ι))
        (F₁ : Panel.ResidueMaps (inertiaMarks N m) (markedWeights (factorAt N θ) hd) W₁)
        (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
          (Panel.iw W ι) U₀ (R₀.reindex (toFixed N h)) P₀),
        ThreeCongruences e D₁ r B B₁ F₁ L₀ v₀ hd hl :=
  AtAuxiliary.congruences (P₁:=markedWeights (factorAt N θ) hd)
    (R₀:=R₀.reindex (toFixed N (show S ⊆ expand S (N.run.y m) from Set.subset_union_left)))
    (hall l hl₀ m hd) hd hb hl hw hι L₀

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllAuxiliaries.congruences

end


-- AnyRealization
section




/-! # The three congruence towers over the original definite space -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

attribute [local instance] gridAct productAct


variable {Y₀ : Type u}
    {A₀ : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite} {hs : ContainsP S p}
    {N : Marking L p ρ C hS A₀} [DecidableEq N.J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (FixedPlace N)}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {v₀ : X.t} {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 2000000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [Algebra K K'] {J : FieldView K K'}
    {D' : Definite J (Fintype.card ι)} {M₀ : SplitComponents ι D'}

inductive ControlledRealization (B₀ : Primes.Ground L p ρ) (N : Marking L p ρ C hS A₀)
    [DecidableEq N.J] (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (hs : ContainsP S p)
    (z₀ : ℂ ≃+* F) (M₀ : SplitComponents ι D') (v₀ : X.t) : Prop
  | space {A Y₀ : Type u} (T₀ : CompactPoints A) [NonarchimedeanGroup T₀.H]
      [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
      [TopologicalSpace (primary X).GroupAt] [IsTopologicalGroup (primary X).GroupAt]
      {s₁ : X.t → ℕ} (hs₁ : ∀ v, 0 < s₁ v)
      (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
      (R₀ : Representatives A (FixedPlace N)) (P₀ : Adeles.Level A Y₀)
      (U₀ : Subgroup T₀.H)
      (hl : T₀.At P₀ U₀)
      (hp : c₀.factorMap.Isolates U₀ (allFactors (lower X hs₁).K))
      (he : ∀ i j, SphericalBox c₀ U₀ (R₀.good i j))
      (hsph : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
      (hi : Continuous c₀.incl)
      (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
      (hn : NearPrimary c₀) (ho : OrdinaryGroup.EntryTopology o)
      (hm : M₀.LocalComponents S p c₀ U₀ (U₀ ⊓ c₀.proj.ker) z₀ R₀)
      (hb : BaseModels L T₀ R₀ U₀ κ hs z₀)
      (ha : AllAuxiliaries D₁ r B₀ B₁ c₀ o R₀ θ κ hs z₀ U₀ (lower X hs₁) P₀)

      (ordinary :
         ∀ (l : ℕ), 0 < l → ∀ (m : ℕ) (hd : AtDepth N m l b₀)
         (L₀ : GoodLabels (GoodIndex ρ (expand S (N.run.y m))) D₀.D),
         let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
         ∃ e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p,
           (∀ i, BUFM.InverseBases.Coordinates.Tests
             ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
           ∃ (W₁ : N.J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
             (q : T₀.Part (Panel.ProductGroup W₁ ι))
             (F₁ : Panel.ResidueMaps (inertiaMarks N m) (markedWeights (factorAt N θ) hd) W₁)
             (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
               (Panel.iw W ι) U₀ (R₀.reindex (toFixed N h)) P₀),
             ThreeCongruences e D₁ r B B₁ F₁ L₀ v₀ hd hsph)

omit [IsTopologicalRing F] in
theorem Realization.control [CharZero F] [IsAlgClosed F]
    (hι : Function.Injective (algebraMap D₀.D F))
    (hr : Realization B₀ N D₁ r B₁ κ θ hs z₀ M₀ v₀)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b₀) :
    ControlledRealization B₀ N D₁ r B₁ κ θ hs z₀ M₀ v₀ := by
  cases hr with
  | space T₀ hs₁ c₀ o R₀ P₀ U₀ hl hx he hsph hi hf hn ho hm hbase ha =>
    obtain ⟨W',hw⟩ := hl.decomposition z₀
    have hpr : PrimaryBase X c₀ o v₀ := ⟨hp,hb,hf,hn,ho⟩
    exact .space T₀ hs₁ c₀ o R₀ P₀ U₀ hl hx he hsph hi hf hn ho hm hbase ha
      (ha.congruences hpr hsph hw hι)

omit [IsTopologicalRing F] in
theorem ControlledRealization.forms [Nonempty ι]
    (hr : ControlledRealization B₀ N D₁ r B₁ κ θ hs z₀ M₀ v₀)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b₀) :
    LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ M₀ z₀ hs := by
  cases hr with
  | space T₀ hs₁ c₀ o R₀ P₀ U₀ hl hx he hsph hi hf hn ho hm hbase ha _ordinary =>
    haveI : Fintype (primary X).V := inferInstanceAs (Fintype X.t)
    haveI : Nonempty (primary X).ι := inferInstanceAs (Nonempty ι)
    have hpr : PrimaryBase X c₀ o v₀ := ⟨hp,hb,hf,hn,ho⟩
    have hbox := box_of_isolates hx
    exact .forms R₀ P₀ hj.character (old_prime X j) T₀ (primary X) hsph
      (W₀:=lower X hs₁) (c₀:=c₀) ⟨hl,⟨_,hbox⟩,he⟩ hbox hi hm hbase
      (ha.products hpr hsph)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Realization.control
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ControlledRealization.forms

end
end


-- AnyAdeles
section



/-! # Control on the comparison field with the original catalogue and markings -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 38000000
set_option synthInstance.maxHeartbeats 300000


open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 2200000
namespace DefiniteCatalogue

variable (D : DefiniteCatalogue.{u})

def atAllCongruences (R₁ : ReciprocitySystem.{u}) (C : ClassicalPrimes K p)
    (B₀ : Primes.Ground L p ρ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (hs : ContainsP S p)
    (J : FieldView K K') (c : Coefficient.Comparison D₀.D)
    {j : ℕ} (hj : OldDepth X j) (v₀ : X.t) : Prop :=
  letI := Valued.mk' c.A.valuation
  ∃ A : Set ℕ, A.Finite ∧ ∀ N : Marking L p ρ C (FieldLevel.finite L) A,
    ∃ _ : DecidableEq N.J,
      DeepAxes.ControlledRealization B₀ N D₁ (primaryUnits R₁ X) (oldUnits R₁ hj)
        κ θ hs c.j (D.components J ι) v₀

variable {R₁ : ReciprocitySystem.{u}}

theorem onAdeles.control {j : ℕ} {hj : OldDepth X j} {v₀ : X.t}
    {c : Coefficient.Comparison D₀.D}
    (h : D.onAdeles R₁ C B₀ D₁ κ θ hs J c hj v₀)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : Ready S₀ τ₀ D₁ κ θ) :
    D.atAllCongruences R₁ C B₀ D₁ κ θ hs J c hj v₀ := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨A,ha,hr⟩ := h
  refine ⟨A,ha,fun N ↦ ?_⟩
  obtain ⟨d,h₁⟩ := hr N
  letI : CharZero (Coefficient.Closure D₀.D) := c.j.symm.toRingHom.charZero
  exact ⟨d,h₁.control (Coefficient.closure_injective D₀.D) hp hb.bound⟩

theorem atAllCongruences.levels [Nonempty ι] {j : ℕ} {hj : OldDepth X j} {v₀ : X.t}
    {c : Coefficient.Comparison D₀.D}
    (h : D.atAllCongruences R₁ C B₀ D₁ κ θ hs J c hj v₀)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : Ready S₀ τ₀ D₁ κ θ) :
    D.provides C B₀ S₀ τ₀ D₁ κ θ hs J c := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨A,ha,hr⟩ := h
  refine ⟨A,ha,fun N ↦ ?_⟩
  obtain ⟨d,h₁⟩ := hr N
  exact ⟨d,h₁.forms hp hb.bound⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.onAdeles.control
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.atAllCongruences.levels


end
end


-- AnyEveryMarking
section



/-! # Ordinary control for every marking, with empty exceptional set

Retain the marking supplied by the restricted spectrum. At a fixed marking a
single decidable equality serves both the definite levels and the controlled
realizations for all choices of old depth and distinguished place.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient DescentPrime Reduction SinglePlace
open Adeles Isobaric.Chamber TameGeometry Catalogue Catalogue.FullSpace Ordinary
open Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
open scoped Classical
universe u

def controlAtEveryMarking (D : DefiniteCatalogue.{u}) (R₁ : ReciprocitySystem.{u})
    (E : Arithmetic.{u}) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, PositiveField J ρ → Admissible J S ℓ →
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ (c : Coefficient.Comparison V.D),
      letI := Valued.mk' c.A.valuation
      ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅,
        ∃ _ : DecidableEq N.J,
          LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ (D.components J ι) c.j hs ∧
          ∀ {j : ℕ} (hj : OldDepth (a.space E) j) (v₀ : (a.space E).t),
            DeepAxes.ControlledRealization B₀ N D₁ (primaryUnits R₁ (a.space E))
              (oldUnits R₁ hj) κ θ hs c.j (D.components J ι) v₀

variable {D : DefiniteCatalogue.{u}} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}}

theorem restricted.controlAtEveryMarking (H : D.restricted R₁ E) :
    D.controlAtEveryMarking R₁ E := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  obtain ⟨W,hW⟩ := H (L:=L) (p:=p) (V:=V) (ψ:=ψ) J hp ha
  intro hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hR c
  letI := Valued.mk' c.A.valuation
  letI : CharZero (Coefficient.Closure V.D) := c.j.symm.toRingHom.charZero
  intro N
  obtain ⟨j,hj⟩ := a.common_old E hs hR.bound hR.depth
  obtain ⟨v⟩ := a.distinguished E hs
  obtain ⟨dec,hN⟩ := hW hs B₀ ht a hR c hj N
  letI := dec
  have h₀ := (hN.realization v).control (Coefficient.closure_injective V.D) (a.above E) hR.bound
  refine ⟨dec,h₀.forms (a.above E) hR.bound,?_⟩
  intro k hk w
  obtain ⟨dec',hN'⟩ := hW hs B₀ ht a hR c hk N
  have he : dec' = dec := Subsingleton.elim _ _
  subst dec'
  exact (hN'.realization w).control (Coefficient.closure_injective V.D) (a.above E) hR.bound

theorem controlAtEveryMarking.levels (H : D.controlAtEveryMarking R₁ E) : D.levels E := by
  intro K K' _ _ _ _ _ ι Z R T _ de _ _ _ _
  letI order : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have e : de = order.toDecidableEq := Subsingleton.elim _ _
  subst de
  intro P d ν ρ S L p _ V _ ψ J ℓ hJ hA hs B₀ κ θ hθ b l a _ S₀ τ₀ D₁ hR c
  letI := Valued.mk' c.A.valuation
  refine ⟨∅,Set.finite_empty,fun N ↦ ?_⟩
  obtain ⟨dec,hf,_⟩ := H J hJ hA hs B₀ hθ a hR c N
  exact ⟨dec,hf⟩

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end

#check @BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.restricted.controlAtEveryMarking
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.restricted.controlAtEveryMarking
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.levels

end


-- AnyProvides
section



/-! # Control before passing from restricted products to finite levels -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000


open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 38000000
set_option synthInstance.maxHeartbeats 522000
namespace DefiniteCatalogue

variable (D : DefiniteCatalogue.{u})

def everyCongruence (R₁ : ReciprocitySystem.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, PositiveField J ρ → Admissible J S ℓ →
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ c, ∀ {j : ℕ} (hj : OldDepth (a.space E) j) (v₀ : (a.space E).t),
    D.atAllCongruences R₁ (E.primes K p) B₀ D₁ κ θ hs J c hj v₀

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}}


theorem adeles.control (H : D.adeles R₁ E) : D.everyCongruence R₁ E := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hJ hA
  intro hs B₀ κ θ hθ b l a _ S₀ τ₀ D₁ hR c j hj v₀
  exact onAdeles.control D (H J hJ hA hs B₀ hθ a hR c hj v₀) (a.above E) hR

theorem restricted.control (H : D.restricted R₁ E) : D.everyCongruence R₁ E :=
  adeles.control (restricted.adeles H)

theorem everyCongruence.levels (H : D.everyCongruence R₁ E) : D.levels E := by
  intro K K' _ _ _ _ _ ι Z R T _ de _ _ _ _
  letI order : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have e : de = order.toDecidableEq := Subsingleton.elim _ _
  subst de
  intro P d ν ρ S L p _ V _ ψ J ℓ hJ hA hs B₀ κ θ hθ b l a _ S₀ τ₀ D₁ hR c
  obtain ⟨j,hj⟩ := a.common_old E hs hR.bound hR.depth
  obtain ⟨v₀⟩ := a.distinguished E hs
  have hh := H J hJ hA hs B₀ hθ a hR c hj v₀
  exact atAllCongruences.levels D hh (a.above E) hR

theorem adeles.levels_via_control (H : D.adeles R₁ E) : D.levels E :=
  everyCongruence.levels (adeles.control H)

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.restricted.control
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.adeles.levels_via_control



end
end
