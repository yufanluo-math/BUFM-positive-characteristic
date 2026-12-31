import CoreBatch10311
import CoreBatch10498
import CoreBatch10236
import CoreBatch10328
import CoreBatch10287
import CoreBatch10238
import CoreBatch10247


-- FixedDepthNested
section


/-! # One nested sequence of admissible depths for the whole ordinary tower -/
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
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open Catalogue.FullSpace
variable {j : ℕ} [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}

/-- Choices at level i can satisfy an arbitrary prior lower bound.
This also yields a sequence going to infinity at every primary place. -/
theorem select_nested (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t) (start : ℕ → X.t → ℕ)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b₀) :
    ∃ t : ℕ → X.t → ℕ, (∀ i v, 0 < t i v) ∧
      (∀ i v, start i v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧
      (∀ i v, t i v ≤ t (i+1) v) ∧ ∃ h : ∀ i, DeepAxes D₁ i r (t i),
        ∀ i, (h i).Range C v₀ := by
  let req (i : ℕ) (l : X.t → ℕ) (v : X.t) := max (max i (start i v)) (l v)
  let step (i : ℕ) (l : X.t → ℕ) :=
    Classical.choose (select D₁ i r C v₀ (req i l) hp hb)
  have spec (i : ℕ) (l : X.t → ℕ) :
      (∀ v, 0 < step i l v) ∧ (∀ v, req i l v ≤ step i l v) ∧
        ∃ h : DeepAxes D₁ i r (step i l), h.Range C v₀ :=
    Classical.choose_spec (select D₁ i r C v₀ (req i l) hp hb)
  let source : ℕ → X.t → ℕ := Nat.rec (fun _ ↦ 0) step
  let t (i : ℕ) := step i (source i)
  refine ⟨t,fun i ↦ (spec i _).1,?_,?_,?_,
    fun i ↦ Classical.choose (spec i (source i)).2.2,
    fun i ↦ Classical.choose_spec (spec i (source i)).2.2⟩
  · exact fun i v ↦ (le_max_right _ _).trans
      ((le_max_left _ _).trans ((spec i (source i)).2.1 v))
  · exact fun i v ↦ (le_max_left _ _).trans
      ((le_max_left _ _).trans ((spec i (source i)).2.1 v))
  exact fun i v ↦ (le_max_right _ _).trans ((spec (i+1) (source (i+1))).2.1 v)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.select_nested

end


-- FixedDepthBuilt
section




/-! # Control on the fixed-Q auxiliary cosets from the original arithmetic build -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 26400000
set_option synthInstance.maxHeartbeats 1620000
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
    

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth
variable {j l : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u} [Fintype J] [DecidableEq J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J O p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W) (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
variable [IsLocalRing O] [IsNoetherianRing O] [Finite (IsLocalRing.ResidueField O)]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharP (IsLocalRing.ResidueField O) p]
    {K' : Type u} [Field K'] [Algebra O K']
    (r : LocalUnits X) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i))
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : ∀ i, (h i).Range C v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : ∀ i, Grid.Deeper w₀ (lower X (ht i)))
    (hp : ∀ i, c₀.OpenAt (allFactors (lower X (ht i)).K))
    (htop : ∀ i, c₀.OpenAt (allFactors ((h i).level (ht i)).K))
    (haway : o.OpenAt (kernelGroup (C.levels ι).oldMap))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι)))
    (F : ∀ i, ((h i).build (ht i) B C F₁ deep (hr i) hf (hd i)
      (hp i) (htop i) haway hq hi hk).Realization)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)

/-- At each level the input is a decomposition of the whole space
with scalar action of good operators. The ordinary summand, norm
maps, bases and all specializations are constructed in the proof. -/
theorem built_control (L₀ : GoodLabels I₀ O) (hle : ∀ i v, t i v ≤ t (i+1) v)
    (hι : Function.Injective (algebraMap O K'))
    (spec : ∀ i, ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (J' : E → Type u)
        (α : I₀ → E → ℕ → K') (Z : FiniteSpectrum (F i).Y E J' K'),
      Z.Good (F i).QY R₀ α) :
    letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (F i).Y := fun i ↦ (F i).allAction reps
    letI : ∀ i, Fintype (F i).Y := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryY.level.finite
    letI : ∀ i, DecidableEq (F i).Y := fun _ ↦ Classical.typeDecidableEq _
    let Δ := oldGroup X j × GroupOf (J × ι) (p^(2*l))
    let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ i))
    ∃ Q : ∀ i, Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).Y,
      (∀ i, (Q i).P = (F i).QY) ∧
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt (oldAndAux B C F₁) (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (A:=MonoidAlgebra (BUFM.InverseBases.GroupRing.Weight
            (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O π) Δ)
          (R := fun i ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.GroupRing.comparison (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π) := by
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
      GroupOf (J × ι) (p^(2*l))) (F i).Y := fun i ↦ (F i).allAction reps
  letI : ∀ i, Fintype (F i).Y := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryY.level.finite
  letI : ∀ i, DecidableEq (F i).Y := fun _ ↦ Classical.typeDecidableEq _
  let Δ := oldGroup X j × GroupOf (J × ι) (p^(2*l))
  have hΔ : IsPGroup p Δ := Cover.power_product Cover.power_diagonal Cover.power_diagonal
  have one (i : ℕ) :
      ∃ S : Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).Y,
        S.P = (F i).QY ∧ ∃ L : Ray T₀ c₀ S, CartanAt (oldAndAux B C F₁) (h i) (ht i) L := by
    obtain ⟨E,f,g,J',α,Z,hZ⟩ := spec i
    exact cartan_site B C F₁ (h i) (ht i) deep (hr i) hf (hd i) (hp i) (htop i)
      haway hq hi hk (F i) reps (separate_positive reps B.initial.separate) hι Z hZ
  choose Q hQ using one
  choose L hL using fun i ↦ (hQ i).2
  exact ⟨Q,fun i ↦ (hQ i).1,fun i ↦ (hQ i).2,
    cartan_control D₁ r t ht hle h L₀ Q L hL reps hΔ⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.built_control

end


-- FixedDepthCoarseBuilt
section




/-! # Control on the two coarser levels from the original arithmetic build -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 26400000
set_option synthInstance.maxHeartbeats 1620000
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
    

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth
variable {j l : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u} [Fintype J] [DecidableEq J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J O p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W) (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
variable [IsLocalRing O] [IsNoetherianRing O] [Finite (IsLocalRing.ResidueField O)]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharP (IsLocalRing.ResidueField O) p]
    {K' : Type u} [Field K'] [Algebra O K']
    (r : LocalUnits X) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i))
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : ∀ i, (h i).Range C v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : ∀ i, Grid.Deeper w₀ (lower X (ht i)))
    (hp : ∀ i, c₀.OpenAt (allFactors (lower X (ht i)).K))
    (htop : ∀ i, c₀.OpenAt (allFactors ((h i).level (ht i)).K))
    (haway : o.OpenAt (kernelGroup (C.levels ι).oldMap))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι)))
    (F : ∀ i, ((h i).build (ht i) B C F₁ deep (hr i) hf (hd i)
      (hp i) (htop i) haway hq hi hk).Realization)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)

include reps in
theorem built_hyperspecial (L₀ : GoodLabels I₀ O) (hle : ∀ i v, t i v ≤ t (i+1) v)
    (hι : Function.Injective (algebraMap O K'))
    (spec : ∀ i, ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (J' : E → Type u)
        (α : I₀ → E → ℕ → K') (Z : FiniteSpectrum (F i).Y E J' K'),
      Z.Good (F i).QY R₀ α) :
    letI : ∀ i, Fintype (F i).L := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryL.level.finite
    letI : ∀ i, DecidableEq (F i).L := fun _ ↦ Classical.typeDecidableEq _
    let Δ := oldGroup X j
    let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ i))
    ∃ Q : ∀ i, Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).L,
      (∀ i, (Q i).P = (F i).QL) ∧
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt (oldOnly B C) (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (A:=MonoidAlgebra (BUFM.InverseBases.GroupRing.Weight
            (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O π) Δ)
          (R := fun i ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.GroupRing.comparison (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π) := by
  letI : ∀ i, Fintype (F i).L := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryL.level.finite
  letI : ∀ i, DecidableEq (F i).L := fun _ ↦ Classical.typeDecidableEq _
  let Δ := oldGroup X j
  have hΔ : IsPGroup p Δ := Cover.power_diagonal
  have one (i : ℕ) :
      ∃ S : Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).L,
        S.P = (F i).QL ∧ ∃ L : Ray T₀ c₀ S, CartanAt (oldOnly B C) (h i) (ht i) L := by
    obtain ⟨E,f,g,J',α,Z,hZ⟩ := spec i
    obtain ⟨Q,S,hQ,hS,hX,hL⟩ := coarse_cartan B C F₁ (h i) (ht i)
      deep (hr i) hf (hd i) (hp i) (htop i) haway hq hi hk (F i) reps hι Z hZ
    exact ⟨S,hS,hL⟩
  choose Q hQ using one
  choose L hL using fun i ↦ (hQ i).2
  exact ⟨Q,fun i ↦ (hQ i).1,fun i ↦ (hQ i).2,
    cartan_control D₁ r t ht hle h L₀ Q L hL reps hΔ⟩

include reps in
theorem built_iwahori (L₀ : GoodLabels I₀ O) (hle : ∀ i v, t i v ≤ t (i+1) v)
    (hι : Function.Injective (algebraMap O K'))
    (spec : ∀ i, ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (J' : E → Type u)
        (α : I₀ → E → ℕ → K') (Z : FiniteSpectrum (F i).Y E J' K'),
      Z.Good (F i).QY R₀ α) :
    letI : ∀ i, Fintype (F i).X := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryX.level.finite
    letI : ∀ i, DecidableEq (F i).X := fun _ ↦ Classical.typeDecidableEq _
    let Δ := oldGroup X j
    let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
      (pow_dvd_pow p (Nat.le_succ i))
    ∃ Q : ∀ i, Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).X,
      (∀ i, (Q i).P = (F i).QX) ∧
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt (oldIwahori B C) (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (A:=MonoidAlgebra (BUFM.InverseBases.GroupRing.Weight
            (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O π) Δ)
          (R := fun i ↦ MonoidAlgebra O (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.GroupRing.comparison (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) O Δ π) := by
  letI : ∀ i, Fintype (F i).X := fun i ↦ @Fintype.ofFinite _ (F i).ordinaryX.level.finite
  letI : ∀ i, DecidableEq (F i).X := fun _ ↦ Classical.typeDecidableEq _
  let Δ := oldGroup X j
  have hΔ : IsPGroup p Δ := Cover.power_diagonal
  have one (i : ℕ) :
      ∃ S : Site R₀ O (GroupOf X.WeightIndex (p^i) × Δ) (F i).X,
        S.P = (F i).QX ∧ ∃ L : Ray T₀ c₀ S, CartanAt (oldIwahori B C) (h i) (ht i) L := by
    obtain ⟨E,f,g,J',α,Z,hZ⟩ := spec i
    obtain ⟨Q,S,hQ,hS,hX,hL⟩ := coarse_cartan B C F₁ (h i) (ht i)
      deep (hr i) hf (hd i) (hp i) (htop i) haway hq hi hk (F i) reps hι Z hZ
    exact ⟨Q,hQ,hX⟩
  choose Q hQ using one
  choose L hL using fun i ↦ (hQ i).2
  exact ⟨Q,fun i ↦ (hQ i).1,fun i ↦ (hQ i).2,
    cartan_control D₁ r t ht hle h L₀ Q L hL reps hΔ⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.built_hyperspecial
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.built_iwahori

end


-- FixedDepthPrimary
section




/-! # The single fixed-Q spectrum from the arithmetic input over primary levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 22600000
set_option synthInstance.maxHeartbeats 1510000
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

omit [IsAlgClosed F] [DecidableEq X.s] [MulAction (primary X).GroupAt A] in
theorem model_eigen :
    ActsAtGood R₀ (TransferBefore A a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) := by
  intro Y _ P U s r α h i j x hx
  obtain ⟨⟨V,_,hv⟩,_⟩ := h
  rw [(hv i).2]
  exact (hv i).1.some.eigen (ComplexRoots.square _ i.z.v) j hx

variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)

omit [Fintype J] in
theorem primary_spectrum
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : h.Range B₁.chars v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hp : c₀.OpenAt (allFactors (lower X ht).K))
    (htop : c₀.OpenAt (allFactors (h.level ht).K))
    (haway : o.OpenAt (kernelGroup (B₁.chars.levels ι).oldMap))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι)))
    (Z : (h.build ht B B₁.chars F₁ deep hr hf hd hp htop haway hq hi hk).Realization)
    (hl : o.OpenAt (kernelGroup (B₁.chars.levels ι).χ))
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hc : OverPrimary D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀ U₀ w₀ At) :
    ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (J' : E → Type u)
        (α : GoodIndex ρ V₀ → E → ℕ → F) (D : FiniteSpectrum Z.Y E J' F),
      D.Good Z.QY R₀ α := by
  obtain ⟨V₁,hu⟩ := UpperPoints.columns_exist (frames X) (c:=c₀) (W:=w₀) B.ordinary B.base
  let b := h.build ht B B₁.chars F₁ deep hr hf hd hp htop haway hq hi hk
  have ha : b.AtOrder V₁
      (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At := by
    have hi : AtAllPlaces D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀
        (h.finalLevel ht B B₁.chars (kernelGroup (Panel.retained F₁.chars.δ ι))) At := by
      rw [h.final_eq]
      exact hc _ ((h.insideP ht).trans hd.inclusion) htop
    change b.AtSubgroup V₁
      (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At
    intro E f hn
    obtain ⟨V,hm,hw⟩ := hi E f hn
    refine ⟨fun i ↦ V.complex.values z₀ i.z,V.rep θ,?_,hw⟩
    intro Y₁ _ Q l hg
    exact h.before ht B hd hu hl hm Q l hg
  exact Z.spectrum (b:=TransferBefore A a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀)
    (c:=TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀)
    hs hu.global z₀ hw TransferOnComponents.to_level TransferBefore.restricts
    (model_eigen (X:=X) (a:=a) (B₀:=B₀) (κ:=κ) (θ:=θ) (z₀:=z₀)
      (D₁:=D₁) (hj:=hj) (hv:=hv) (R₀:=R₀)) ha

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.primary_spectrum

end


-- FixedDepthResult
section



/-! # Proposition 13.3 for a fixed auxiliary product over the primary levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 39400000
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

/-- The groups, cosets and character at each level are retained
in the conclusion. The comparison with the product group algebra
uses the prescribed reductions at all weight exponents. -/
def FixedSystem (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (F₁ : Panel.ResidueMaps Z₁ P₁ W₁) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    (v₀ : X.t) : Prop :=
  let Δ := oldGroup X j × GroupOf (J × ι) (p^(2*l))
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧
    (∀ i v, t i v ≤ t (i+1) v) ∧ (∀ i, (h i).Range B₁.chars v₀) ∧
    ∃ (Y : ℕ → Type u) (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i))
      (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, DecidableEq (Y i))
      (Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i)),
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt (oldAndAux B B₁.chars F₁) (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (A:=MonoidAlgebra (BUFM.InverseBases.GroupRing.Weight
            (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D π) Δ)
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.GroupRing.comparison (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)

theorem fixed_control
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀) (he : EntryTopology q)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (hc : OverPrimary D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) At)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    FixedSystem D₁ r B B₁ F₁ L₀ v₀ := by
  obtain ⟨t,ht,hstart,hi,hle,h,hr⟩ :=
    select_nested D₁ r B₁.chars v₀ (fun _ ↦ s₁) hb.over hb.bound
  have hd := fun i ↦ deeper (frames X) hs₁ (ht i) (hstart i)
  have H := EntryTopology.principal (L:=panels X) (ι:=ι) hb.primary
  have hp (i : ℕ) : c₀.OpenAt (allFactors (lower X (ht i)).K) := H.open_full (t i)
  have htop (i : ℕ) : c₀.OpenAt (allFactors ((h i).level (ht i)).K) :=
    H.open_fine ((h i).entries (orderIndex ι))
  have ha := hb.away.principal.open_old B₁.chars
  have hk := he.principal.open_kernel F₁.chars
  have hl := hb.away.principal.open_kernel B₁.chars
  let ab (i : ℕ) := (h i).build (ht i) B B₁.chars F₁ deep (hr i) hb.faithful
    (hd i) (hp i) (htop i) ha hq he.principal.open_iw hk
  let Z : ∀ i, (ab i).Realization := fun i ↦ Classical.choice (ab i).realize
  have spec := fun i ↦ primary_spectrum (h i) (ht i) B deep (hr i) hb.faithful
    (hd i) (hp i) (htop i) ha hq he.principal.open_iw hk (Z i) hl hs hw hc
  obtain ⟨Q,_,hrays,hlim⟩ := built_control B B₁.chars F₁ r D₁ t ht h deep hr hb.faithful
    hd hp htop ha hq he.principal.open_iw hk Z hs L₀ hle hι spec
  exact ⟨t,ht,h,hstart,hi,hle,hr,fun i ↦ (Z i).Y,fun i ↦ (Z i).allAction hs,
    fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite,
    fun _ ↦ Classical.typeDecidableEq _,Q,hrays,hlim⟩

/-- This is the original fixed product input before extracting
the separate finite towers for patching. -/
theorem AtAuxiliary.control
    (hA : AtAuxiliary D₁ r B₀ B₁ c₀ o Z₁ P₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) P₀ At)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    ∃ (W₁ : J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
      (q : T₀.Part (Panel.ProductGroup W₁ ι))
      (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
      (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
        (Panel.iw W ι) U₀ R₀ P₀),
      FixedSystem D₁ r B B₁ F₁ L₀ v₀ := by
  cases hA with
  | factors q F₁ B he hq hc =>
    exact ⟨_,_,q,F₁,B,fixed_control B deep hb he hq hs hw hι hc L₀⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.fixed_control
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.control

end


-- FixedDepthThree
section



/-! # Proposition 13.3 at all three quotient levels for the same auxiliary set -/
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

def OnCosets {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} (ψ : V →* Δ)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (P : ∀ i, Adeles.Level A (Y i)) : Prop :=
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i),
      (∀ i, (Q i).P = P i) ∧
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt ψ (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (A:=MonoidAlgebra (BUFM.InverseBases.GroupRing.Weight
            (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D π) Δ)
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.GroupRing.comparison (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)

def ThreeSystems (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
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
    (letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
     letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
     letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
     OnCosets (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).Y)
       (oldAndAux B B₁.chars F₁) r ht h L₀ (fun i ↦ (Z i).QY)) ∧
    (letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     OnCosets (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).X)
       (oldIwahori B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QX)) ∧
    (letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     OnCosets (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).L)
       (oldOnly B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QL))

theorem three_levels
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀) (he : EntryTopology q)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (hc : OverPrimary D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) At)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    ThreeSystems D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  obtain ⟨t,ht,hstart,hi,hle,h,hr⟩ :=
    select_nested D₁ r B₁.chars v₀ (fun _ ↦ s₁) hb.over hb.bound
  have hd := fun i ↦ deeper (frames X) hs₁ (ht i) (hstart i)
  have H := EntryTopology.principal (L:=panels X) (ι:=ι) hb.primary
  have hp (i : ℕ) : c₀.OpenAt (allFactors (lower X (ht i)).K) := H.open_full (t i)
  have htop (i : ℕ) : c₀.OpenAt (allFactors ((h i).level (ht i)).K) :=
    H.open_fine ((h i).entries (orderIndex ι))
  have ha := hb.away.principal.open_old B₁.chars
  have hk := he.principal.open_kernel F₁.chars
  have hl := hb.away.principal.open_kernel B₁.chars
  let ab (i : ℕ) := (h i).build (ht i) B B₁.chars F₁ deep (hr i) hb.faithful
    (hd i) (hp i) (htop i) ha hq he.principal.open_iw hk
  let Z : ∀ i, (ab i).Realization := fun i ↦ Classical.choice (ab i).realize
  have spec := fun i ↦ primary_spectrum (h i) (ht i) B deep (hr i) hb.faithful
    (hd i) (hp i) (htop i) ha hq he.principal.open_iw hk (Z i) hl hs hw hc
  refine ⟨t,ht,h,hstart,hr,hb.faithful,hp,htop,ha,hq,he.principal.open_iw,hk,Z,
    hi,hle,?_,?_,?_⟩
  · exact built_control B B₁.chars F₁ r D₁ t ht h deep hr hb.faithful
      hd hp htop ha hq he.principal.open_iw hk Z hs L₀ hle hι spec
  · exact built_iwahori B B₁.chars F₁ r D₁ t ht h deep hr hb.faithful
      hd hp htop ha hq he.principal.open_iw hk Z hs L₀ hle hι spec
  · exact built_hyperspecial B B₁.chars F₁ r D₁ t ht h deep hr hb.faithful
      hd hp htop ha hq he.principal.open_iw hk Z hs L₀ hle hι spec

/-- This is the original fixed product input before extracting
the separate finite towers for patching. -/
theorem AtAuxiliary.three_levels
    (hA : AtAuxiliary D₁ r B₀ B₁ c₀ o Z₁ P₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) P₀ At)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    ∃ (W₁ : J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
      (q : T₀.Part (Panel.ProductGroup W₁ ι))
      (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
      (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
        (Panel.iw W ι) U₀ R₀ P₀),
      ThreeSystems D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  cases hA with
  | factors q F₁ B he hq hc =>
    exact ⟨_,_,q,F₁,B,BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.three_levels B deep hb he hq hs hw hι hc L₀⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.three_levels
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.three_levels

end


-- WeightAtAuxiliary
section



/-! # The primary system and its exact power-series coordinates -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 39400000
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

/-- The groups, cosets and character at each level are retained
in the conclusion. The comparison with the product group algebra
uses the prescribed reductions at all weight exponents. -/
def PowerSystem (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (F₁ : Panel.ResidueMaps Z₁ P₁ W₁) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    (v₀ : X.t) : Prop :=
  let Δ := oldGroup X j × GroupOf (J × ι) (p^(2*l))
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧
    (∀ i v, t i v ≤ t (i+1) v) ∧ (∀ i, (h i).Range B₁.chars v₀) ∧
    ∃ (Y : ℕ → Type u) (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i))
      (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, DecidableEq (Y i))
      (Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i)),
      (∀ i, ∃ D : Ray T₀ c₀ (Q i), CartanAt (oldAndAux B B₁.chars F₁) (h i) (ht i) D) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        ∃ e : MvPowerSeries X.WeightIndex D₀.D ≃+*
            BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p,
          (∀ i, BUFM.InverseBases.Coordinates.Tests
            ((BUFM.InverseBases.Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
          BUFM.InverseBases.Over
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.Coordinates.full Δ e)

theorem AtAuxiliary.power_series
    (hA : AtAuxiliary D₁ r B₀ B₁ c₀ o Z₁ P₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) P₀ At)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hι : Function.Injective (algebraMap D₀.D F))
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    ∃ (W₁ : J → Panel.Place.{u}) (_ : MulAction (Panel.ProductGroup W₁ ι) A)
      (q : T₀.Part (Panel.ProductGroup W₁ ι))
      (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
      (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
        (Panel.iw W ι) U₀ R₀ P₀),
      PowerSystem D₁ r B B₁ F₁ L₀ v₀ := by
  obtain ⟨W₁,act,q,F₁,B,U⟩ := hA.control deep hb hs hw hι L₀
  refine ⟨W₁,act,q,F₁,B,?_⟩
  obtain ⟨t,ht,h,hs₀,hi,hle,hr,Y,actY,finY,decY,Q,hQ,B',_⟩ := U
  refine ⟨t,ht,h,hs₀,hi,hle,hr,Y,actY,finY,decY,Q,hQ,B',?_⟩
  have hΔ : IsPGroup p (oldGroup X j × GroupOf (J × ι) (p^(2*l))) :=
    Cover.power_product Cover.power_diagonal Cover.power_diagonal
  exact series_control (p:=p) (σ:=X.WeightIndex) (X:=Y) L₀ Q B' hΔ

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.power_series


end


-- WeightThree
section



/-! # One power series coordinate system for all three levels -/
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

def AtSeries (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} (ψ : V →* Δ)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (P : ∀ i, Adeles.Level A (Y i)) : Prop :=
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
          (BUFM.InverseBases.Coordinates.full Δ e)

omit [DecidableEq { x // x ∈ X.s }] in
theorem OnCosets.as_series (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} {ψ : V →* Δ}
    {r : LocalUnits X} {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v}
    {h : ∀ i, DeepAxes D₁ i r (t i)} {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P : ∀ i, Adeles.Level A (Y i)}
    (hd : IsPGroup p Δ)
    (c : OnCosets (R₀:=R₀) (c₀:=c₀) (Y:=Y) ψ r ht h L₀ P) :
    AtSeries (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P := by
  obtain ⟨Q,hQ,d,B',_⟩ := c
  refine ⟨Q,hQ,d,B',?_⟩
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  have H := BUFM.Control.FixedDepth.control (Δ:=fun i ↦ GroupOf X.WeightIndex (p^i) × Δ)
    (X:=Y) (p:=p) L₀ Q (fun i ↦ (π i).prodMap (MonoidHom.id Δ)) B'
    (fun _ ↦ product_primary p Cover.power_diagonal hd)
    (fun i ↦ fixed_surjective (reduction_onto (σ:=X.WeightIndex) (p:=p) i))
  exact H.over _

def ThreeSeries (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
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
    (letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
     letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
     letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
     AtSeries e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).Y)
       (oldAndAux B B₁.chars F₁) r ht h L₀ (fun i ↦ (Z i).QY)) ∧
    (letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     AtSeries e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).X)
       (oldIwahori B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QX)) ∧
    (letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     AtSeries e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).L)
       (oldOnly B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QL))

theorem AtAuxiliary.three_series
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
      ThreeSeries e D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  obtain ⟨e,he⟩ := BUFM.InverseBases.Coordinates.parameters D₀.D X.WeightIndex p
  obtain ⟨W₁,act,q,F₁,B,U⟩ := hA.three_levels deep hb hs hw hι L₀
  obtain ⟨t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,Y₁,Y₂,Y₃⟩ := U
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
  letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
  letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
  letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
  letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
  refine ⟨e,he,W₁,act,q,F₁,B,t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,?_,?_,?_⟩
  · exact OnCosets.as_series e (Cover.power_product Cover.power_diagonal Cover.power_diagonal) Y₁
  · exact OnCosets.as_series e Cover.power_diagonal Y₂
  · exact OnCosets.as_series e Cover.power_diagonal Y₃
end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.three_series



end


-- AnyCosets
section



/-! # Arbitrary finite quotients on the same family of ordinary modules -/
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

def AtQuotients (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} (ψ : V →* Δ)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (P : ∀ i, Adeles.Level A (Y i)) : Prop :=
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
        ∀ (i : ℕ) (D : Ray T₀ c₀ (Q i)) (Γ : Type u) [CommGroup Γ] [Finite Γ]
          (q : (GroupOf X.WeightIndex (p^i) × Δ) →* Γ), Function.Surjective q →
          ∃ B : Cut (Q i) q, T₀.At B.site.P (kernelGroup (q.comp D.η)) ∧
            Evaluates (Δ:=fun j ↦ GroupOf X.WeightIndex (p^j) × Δ)
              (X:=Y) L₀ Q
              (BUFM.InverseBases.GroupRing.fixed (G:=fun j ↦ GroupOf X.WeightIndex (p^j)) D₀.D Δ π)
              (fun j ↦ (B' j).transition L₀)
              (BUFM.InverseBases.Coordinates.full Δ e) i B

omit [DecidableEq { x // x ∈ X.s }] in
theorem AtSeries.all_quotients {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} {ψ : V →* Δ}
    {r : LocalUnits X} {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v}
    {h : ∀ i, DeepAxes D₁ i r (t i)} {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P : ∀ i, Adeles.Level A (Y i)}
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (a : AtSeries (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P) :
    AtQuotients (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P := by
  obtain ⟨Q,hQ,d,B',H⟩ := a
  refine ⟨Q,hQ,d,B',H,?_⟩
  intro i D Γ _ _ q hq
  exact Ray.specialize (S:=Q) (L:=L₀) (i:=i) D reps q hq H

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtSeries.all_quotients

end


-- AnyThree
section


/-! # All diagonal quotients on the three levels with one choice of axes -/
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

def ThreeQuotients (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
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
    (letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
     letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
     letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
     AtQuotients e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).Y)
       (oldAndAux B B₁.chars F₁) r ht h L₀ (fun i ↦ (Z i).QY)) ∧
    (letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
     letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
     AtQuotients e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).X)
       (oldIwahori B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QX)) ∧
    (letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
     letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
     AtQuotients e (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ (Z i).L)
       (oldOnly B B₁.chars) r ht h L₀ (fun i ↦ (Z i).QL))

theorem AtAuxiliary.all_depths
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
      ThreeQuotients e D₁ r B B₁ F₁ L₀ v₀ deep hs := by
  obtain ⟨e,he,W₁,act,q,F₁,B,U⟩ := hA.three_series deep hb hs hw hι L₀
  obtain ⟨t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,Y₁,Y₂,Y₃⟩ := U
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j ×
        GroupOf (J × ι) (p^(2*l))) (Z i).Y := fun i ↦ (Z i).allAction hs
  letI : ∀ i, Fintype (Z i).Y := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryY.level.finite
  letI : ∀ i, DecidableEq (Z i).Y := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).X := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryX.level.finite
  letI : ∀ i, DecidableEq (Z i).X := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, Fintype (Z i).L := fun i ↦ @Fintype.ofFinite _ (Z i).ordinaryL.level.finite
  letI : ∀ i, DecidableEq (Z i).L := fun _ ↦ Classical.typeDecidableEq _
  refine ⟨e,he,W₁,act,q,F₁,B,t,ht,h,hstart,hr,hf,hp,htop,ha,hq,hi,hk,Z,hn,hle,?_,?_,?_⟩
  · exact AtSeries.all_quotients hs Y₁
  · exact AtSeries.all_quotients hs Y₂
  · exact AtSeries.all_quotients hs Y₃
end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.all_depths




end
