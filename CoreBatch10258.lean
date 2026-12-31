import CoreBatch00744
import CoreBatch10242
import CoreBatch10004
import CoreBatch00351
import CoreBatch00735
import CoreBatch00316


-- Positive.UnitsOnWeightAxes
section



/-! # Descent of the arithmetic diamond coordinates to local units -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG.PlaceRing
variable [NumberField K]
    (δ₀ : Artin (L.primes k).val (L.w k)) (a : ℕ) (j : Fin (Fintype.card ι))


omit [NumberField K] in
theorem has_character :
    ∃ f : (BUFM.PositiveBG.PlaceRing.O (L.primes k).val)ˣ →* GroupOf X.WeightIndex (p^a), IsLocallyConstant f ∧
      f.comp δ₀.δ = D₀.localDiamond a j :=
  δ₀.descend _ ((D₀.on_coordinates a).1.1 j)

def unitCharacter := (D₀.has_character δ₀ a j).choose

omit [NumberField K] in
theorem unit_lc : IsLocallyConstant (D₀.unitCharacter δ₀ a j) :=
  (D₀.has_character δ₀ a j).choose_spec.1

omit [NumberField K] in
theorem unit_value (x : inertia (L.w k)) :
    D₀.unitCharacter δ₀ a j (δ₀.δ x) = D₀.localDiamond a j x :=
  DFunLike.congr_fun (D₀.has_character δ₀ a j).choose_spec.2 x

omit [NumberField K] in
theorem unit_basis (l : Fin (X.ord k).D) :
    D₀.unitCharacter δ₀ a j (δ₀.δ (D₀.u l)) = BUFM.Diagonal.generator (p^a) (⟨k,j,l⟩ : X.WeightIndex) := by
  rw [unit_value,local_basis]

omit [NumberField K] in
theorem unit_torsion (m : ℕ) {u : (BUFM.PositiveBG.PlaceRing.O (L.primes k).val)ˣ} (hu : u^(p^m) = 1) :
    D₀.unitCharacter δ₀ a j u = 1 := by
  obtain ⟨x,rfl⟩ := δ₀.quotient.surjective u
  rw [unit_value]
  change D₀.diamonds a j
    (D₀.A.art.ab (BUFM.PositiveBG.AtCoefficient.incl (L.w k) x)).2 = 1
  rw [D₀.A.art.free_trivial (δ₀.torsion hu),map_one]

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AllArithmeticAxes
section





/-! # The common finite quotient of all unit axes above the coefficient prime -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ)

abbrev LocalUnits (X : FullSpace L p b₀ ι O) :=
  ∀ k : X.t, Artin (L.primes k).val (L.w k)

variable (r : LocalUnits X)

abbrev localRing (X : FullSpace L p b₀ ι O) (v : X.t) := PlaceRing.O (L.primes v).val
abbrev panels (X : FullSpace L p b₀ ι O) (v : X.t) := panel (L.primes v).val

def DeepAxes (t : X.t → ℕ) : Prop :=
  ∀ v j, Deep (t v) ((D₁ v).unitCharacter (r v) a j)

theorem sufficiently_deep :
    ∃ c : ℕ, ∀ t : X.t → ℕ, (∀ v, c ≤ t v) → DeepAxes D₁ a r t := by
  have h : ∀ᶠ c : ℕ in atTop, ∀ v : X.t, ∀ b, c ≤ b →
      ∀ j, Deep b ((D₁ v).unitCharacter (r v) a j) := by
    apply eventually_all.mpr
    intro v
    let e := Fintype.equivFin ι
    obtain ⟨m,hm⟩ := eventually_atTop.1
      (deep_eventually (v:=(L.primes v).val) (ι:=ι)
        (d:=fun i ↦ (D₁ v).unitCharacter (r v) a (e i))
        (fun i ↦ (D₁ v).unit_lc (r v) a (e i)))
    refine (eventually_ge_atTop m).mono (fun _ hn _ hb j ↦ ?_)
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hm _ (hn.trans hb) i
  obtain ⟨c,hc⟩ := h.exists
  exact ⟨c,fun t ht v ↦ hc v _ (ht v)⟩

variable {D₁ a r} {t : X.t → ℕ}

def DeepAxes.map (h : DeepAxes D₁ a r t) (v : X.t) (j : Fin (Fintype.card ι)) :
    FiniteAxis (panels X v) (t v) (GroupOf X.WeightIndex (p^a)) := (h v j).axis

variable (e : ι ≃ Fin (Fintype.card ι))

def convertUnits (e : ι ≃ Fin (Fintype.card ι)) (r : LocalUnits X) (u : DiagonalInertia X) :
    DiagonalUnits (panels X) ι :=
  fun v j ↦ unitsCopy (L.primes v).val ((r v).δ (u (v,e j)))

omit [DecidableEq X.WeightIndex] in
theorem units_onto (r : LocalUnits X) : Function.Surjective (convertUnits e r) := by
  intro u
  choose x hx using fun p : X.t × Fin (Fintype.card ι) ↦
    ((unitsCopy _).surjective.comp (r p.1).quotient.surjective) (u p.1 (e.symm p.2))
  exact ⟨x,funext fun v ↦ funext fun j ↦ by simpa using hx (v,e j)⟩

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.IndependentUnitAxes
section


/-! # Surjectivity and independence of the full product of completed unit axes -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (e : ι ≃ Fin (Fintype.card ι))
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

def entries (h : DeepAxes D₁ a r t) (v : X.t) (i : ι) := h.map v (e i)

theorem read (u : DiagonalInertia X) (v : X.t) (i : ι) :
    (h.entries e v i).f (convertUnits e r u v i) =
      (D₁ v).localDiamond a (e i) (u (v,e i)) :=
  ((h v (e i)).value _).trans ((D₁ v).unit_value _ _ _ _)

theorem value (u : DiagonalInertia X) :
    onTorus (h.entries e) (convertUnits e r u) = diagonalMap D₁ a u := by
  unfold onTorus
  change _ = ∏ i : X.t × Fin (Fintype.card ι), (D₁ i.1).localDiamond a i.2 (u i)
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun v _ ↦ Fintype.prod_equiv e _ _ (h.read e u v))

theorem surjective : Function.Surjective (onTorus (h.entries e)) := by
  intro x
  obtain ⟨u,rfl⟩ := onto D₁ a x
  exact ⟨_,h.value e u⟩

theorem independent (u : DiagonalUnits (panels X) ι) (hu : onTorus (h.entries e) u = 1)
    (v : X.t) (i : ι) : (h.entries e v i).f (u v i) = 1 := by
  obtain ⟨x,rfl⟩ := units_onto e r u
  rw [h.value] at hu
  rw [h.read,← read_slot D₁ a x (v,e i),hu,map_one]

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryWeightQuotient
section


/-! # The finite weight quotient and its exact kernel on the Cartan product -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

def frames (X : FullSpace L p b₀ ι O) (v : X.t) : Panel.Frame (panels X v) ι (Fintype.card ι) :=
  UpperPoints.atPrime (L.primes v).val ι 1

def orderIndex (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  (Fintype.orderIsoFinOfCardEq ι rfl).symm.toEquiv

def primary (X : FullSpace L p b₀ ι O) := grid (frames X)

def lower (X : FullSpace L p b₀ ι O) {t : X.t → ℕ} (ht : ∀ v, 0 < t v) :
    (primary X).Shape := coarse (frames X) ht

def level : (primary X).Shape := fine (frames X) ht (h.entries (orderIndex ι))

def weight : allFactors (lower X ht).K →* GroupOf X.WeightIndex (p^a) :=
  levelCharacter (frames X) ht (h.entries (orderIndex ι))

theorem kernel (x : allFactors (lower X ht).K) :
    h.weight ht x = 1 ↔ x.val ∈ allFactors (h.level ht).K :=
  retained_product _ _ _ (h.independent (orderIndex ι)) x

theorem diagonal_lifts (y : GroupOf X.WeightIndex (p^a)) :
    ∃ x : allFactors (lower X ht).K,
      h.weight ht x = y ∧ (primary X).UnitsAt x.val⁻¹ :=
  lifts _ _ _ (h.surjective (orderIndex ι)) y

theorem onto_weight : Function.Surjective (h.weight ht) := by
  intro y
  obtain ⟨x,hx,_⟩ := h.diagonal_lifts ht y
  exact ⟨x,hx⟩

theorem on_units (x : DiagonalInertia X) :
    h.weight ht (representative (frames X) ht (convertUnits (orderIndex ι) r x))⁻¹ =
      diagonalMap D₁ a x :=
  (rep_inv _ _ _ _).trans (h.value _ x)

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SignedUnitCoordinates
section






/-! # The two diagonal factors with the right-translation convention -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

abbrev oldGroup (X : FullSpace L p b₀ ι O) (j : ℕ) := GroupOf (X.s × ι) (p^j)
abbrev actionGroup (X : FullSpace L p b₀ ι O) (a j : ℕ) :=
  Patch.Coefficients.Factors X.WeightIndex (oldGroup X j) p a

def positivePad (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ) (r : LocalUnits X)
    (v : X.t) (i : ι) (x : localRing X v) :=
  padded ((D₁ v).unitCharacter (r v) a (orderIndex ι i)) x

def signedPad (D₁ : ∀ k, UnitScalars S₀ θ k) (a j : ℕ) (r : LocalUnits X)
    (v : X.t) (i : ι) (x : localRing X v) : actionGroup X a j :=
  ((positivePad D₁ a r v i x)⁻¹,1)

omit [DecidableEq X.s] in
theorem locally_signed (v : X.t) (i : ι) :
    IsLocallyConstant (signedPad D₁ a j r v i) :=
  (pad_lc ((D₁ v).unit_lc (r v) a (orderIndex ι i))).comp
    (fun z ↦ ((z⁻¹,1) : actionGroup X a j))

omit [DecidableEq X.s] [NumberField K] in
theorem trivial_signed (v : X.t) (i : ι) (x : localRing X v) (hx : x^(p^b₀) = 1) :
    signedPad D₁ a j r v i x = 1 := by
  have hh : positivePad D₁ a r v i x = 1 :=
    pad_torsion (fun _ ↦ (D₁ v).unit_torsion (r v) a (orderIndex ι i) b₀) hx
  rw [signedPad,hh,inv_one]
  rfl

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RetainedDeck
section


/-! # The retained diagonal cover before taking adelic points -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

def signedAway (a : ℕ) (C : Panel.Characters hj.params W) (k : X.s) (i : ι) :
    (W k).Kˣ →* actionGroup X a j :=
  (MonoidHom.inr _ _).comp (C.entry k i)⁻¹

omit [DecidableEq X.WeightIndex] [NumberField K] in
theorem old_power (k : X.s) (i : ι) (x : (W k).Kˣ) :
    signedAway a C k i x ^ (p^j) = 1 := by
  rw [signedAway,MonoidHom.comp_apply,← map_pow,Panel.Characters.powers,map_one]

omit [DecidableEq X.WeightIndex] [NumberField K] [DecidableEq X.s] in
theorem old_bound (C : Panel.Characters hj.params W) (k : X.s) :
    p^(j+b₀) ∣ Nat.card (W k).K - 1 := by
  obtain ⟨m,hm⟩ := X.deep k
  rw [hj.common] at hm
  rw [Nat.card_eq_fintype_card,C.card,Nat.add_comm j b₀]
  change _ ∣ Primes.norm (L.primes k).val - 1
  rw [hm,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

def deck (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t) :
    Deck p b₀ ι (actionGroup X a j) (fun v : X.t ↦ ↥(localRing X v)) (fun k : X.s ↦ (W k).K) where
  place := v₀
  pad := signedPad D₁ a j r
  locally := locally_signed
  torsion := trivial_signed
  away := signedAway a C
  exponent _ := j
  quotient := old_power
  depth := old_bound C

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ReadingTheDeck
section


/-! # Reading both components of the action on a product of local subgroups -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

def atMatrix (v : X.t) :
    allFactors (lower X ht).K →* Matrix ι ι (localRing X v) :=
  (integralMatrix (L.primes v).val ι (t v)).comp (component (frames X) ht v)

omit [DecidableEq X.s] in
theorem read_p (g : allFactors (lower X ht).K) :
    ∏ v, ∏ i, signedPad D₁ a j r v i (atMatrix ht v g i i) =
    ((h.weight ht g,1) : actionGroup X a j) := by
  change ∏ v, ∏ i, (MonoidHom.inl _ (oldGroup X j))
    (positivePad D₁ a r v i (atMatrix ht v g i i))⁻¹ =
    MonoidHom.inl _ _ (h.weight ht g)
  simp only [← map_prod,Finset.prod_inv_distrib,weight,levelCharacter,
    MonoidHom.inv_apply]
  apply congrArg
  apply congrArg Inv.inv
  refine Eq.trans ?_ (OrdinaryGroup.total_value (B₀:=frames X) (ht:=ht) (h.entries (orderIndex ι)) g).symm
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro i _
  exact ((h v (orderIndex ι i)).matrix_value (ht v) (component (frames X) ht v g) i).symm

omit [DecidableEq X.WeightIndex] [NumberField K] in
theorem read_old (C : Panel.Characters hj.params W) (g : Panel.iw W ι) :
    ∏ k, ∏ i, signedAway a C k i (Panel.diagonalUnit W k i g) =
      ((1,((C.levels ι).oldMap g)⁻¹) : actionGroup X a j) := by
  simp only [signedAway,MonoidHom.comp_apply,MonoidHom.inv_apply,← map_prod,
    Finset.prod_inv_distrib,C.entries]
  rfl

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AdelicDiagonalCharacter
section


/-! # The diagonal quotient of an adelic compact open subgroup -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

variable {H : Type u} [Group H] {Γ U : Subgroup H}
    (c : H →* (primary X).GroupAt) (o : H →* Panel.ProductGroup W ι)
    (hc : ∀ g ∈ U, c g ∈ allFactors (lower X ht).K)
    (ho : ∀ g ∈ U, o g ∈ Panel.iw W ι)

def pullP : U →* allFactors (lower X ht).K :=
  (c.comp U.subtype).codRestrict _ (fun u ↦ hc _ u.prop)

def pullOld : U →* Panel.iw W ι :=
  (o.comp U.subtype).codRestrict _ (fun u ↦ ho _ u.prop)

def totalAction (C : Panel.Characters hj.params W) : U →* actionGroup X a j :=
  ((h.weight ht).comp (pullP ht c hc)).prod
    (((C.levels ι).oldMap.comp (pullOld o ho))⁻¹)

omit [DecidableEq X.s] [DecidableEq X.WeightIndex] in
theorem algebraic (v : X.t) (u : U)
    (hx : atMatrix ht v (pullP ht c hc u) = 1) : c u.val v = 1 :=
  matrix_one (component (frames X) ht v (pullP ht c hc u)) hx

theorem action_value (C : Panel.Characters hj.params W) (v₀ : X.t) (u : U) :
    h.totalAction ht c o hc ho C u =
    (∏ v, ∏ i, (deck D₁ a r C v₀).pad v i (atMatrix ht v (pullP ht c hc u) i i)) *
    (∏ k, ∏ i, (deck D₁ a r C v₀).away k i (Panel.diagonalUnit W k i (pullOld o ho u))) := by
  unfold deck
  dsimp only
  rw [h.read_p ht,read_old]
  exact Prod.ext (mul_one _).symm (one_mul _).symm

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DeckCoordinates
section


/-! # A faithful completion and the matrix test for the adelic action -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

variable {H : Type u} [Group H] {Γ U : Subgroup H}
    (c : H →* (primary X).GroupAt) (o : H →* Panel.ProductGroup W ι)
    (hc : ∀ g ∈ U, c g ∈ allFactors (lower X ht).K)
    (ho : ∀ g ∈ U, o g ∈ Panel.iw W ι)

def coordinates (C : Panel.Characters hj.params W) (v₀ : X.t)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∀ v : X.t, ram (L.primes v).val * b ≤ t v)
    (hf : ∀ g ∈ Γ, c g v₀ = 1 → g = 1) :
    Adeles.Coordinates Γ (h.totalAction ht c o hc ho C) (deck D₁ a r C v₀) b where
  atP v := (atMatrix ht v).comp (pullP ht c hc)
  upper v g := upper_at (hp v) (ht v) (hb v) (component (frames X) ht v (pullP ht c hc g))
  other k i := (Panel.diagonalUnit W k i).comp (pullOld o ho)
  read := h.action_value ht c o hc ho C v₀
  completion := (Matrix ι ι (panels X v₀).F)ˣ
  localMap := (Pi.evalMonoidHom (fun v : X.t ↦ (Matrix ι ι (panels X v).F)ˣ) v₀).comp c
  faithful := hf
  restricts := algebraic ht c hc v₀

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RangeOfDepths
section



/-! # The common depth bound on the action of the compact level -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints

def required (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p) : ℕ :=
  letI : ∀ v : X.t, CharP (ResidueField (localRing X v)) p := fun v ↦ residue_char _ (hp v)
  threshold (deck D₁ a r C v₀)

structure Range (h : DeepAxes D₁ a r t)
    (C : Panel.Characters hj.params W) (v₀ : X.t) : Prop where
  over : ∀ v : X.t, Primes.below (L.primes v).val = p
  small : bound p (localRing X v₀) ι ≤ b₀
  large : ∃ b, required D₁ a r C v₀ over ≤ b ∧ 2 + Fintype.card ι ≤ b ∧
    ∀ v : X.t, ram (L.primes v).val * b ≤ t v

variable {A : Type u} {T₀ : CompactPoints A} {U : Subgroup T₀.H}
    (c : T₀.H →* (primary X).GroupAt) (o : T₀.H →* Panel.ProductGroup W ι)
    (hc : ∀ g ∈ U, c g ∈ allFactors (lower X ht).K)
    (ho : ∀ g ∈ U, o g ∈ Panel.iw W ι)
    {v₀ : X.t}

theorem Range.test (hr : h.Range C v₀)
    (hf : ∀ g ∈ T₀.Γ, c g v₀ = 1 → g = 1) :
    T₀.DiagonalCoordinates p b₀ ι (h.totalAction ht c o hc ho C) := by
  haveI : ∀ v : X.t, CharP (ResidueField (localRing X v)) p := fun v ↦ residue_char _ (hr.over v)
  obtain ⟨b,hb,hn,hu⟩ := hr.large
  exact .diagonal (h.coordinates ht c o hc ho C v₀ hr.over hu hf) hb hn hr.small

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end
