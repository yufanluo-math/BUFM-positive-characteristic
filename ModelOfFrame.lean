import PanelCoordinatesWitt



/-! # A hyperbolic matrix model on the original topological group -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
open Matrix HalfCuts
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {n c N : ℕ}
attribute [local instance 4000] coordinateOrder
open BUFM.Control Panel PlaceRing
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    (d : P.Valuation) (τ : P.F ≃+* P.F) (B : GL ι P.F) (e : Fin N ≃ ι)

namespace Coordinates

structure Frame (d : P.Valuation) (τ : P.F ≃+* P.F) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (N : ℕ) where
  basis : GL ι P.F
  integral : basis ∈ P.hyp ι
  index : Fin N ≃ ι
  c : ℕ
  σ : Fin N ≃ Slots (N/2) c
  order : StrictMono (entries WallSlope.regular ∘ σ)
  paired : letI := d.absolute.toNormedField
    adapted basis index τ σ

theorem frame {R : Type u} [CommRing R] {τ₀ : R ≃+* R} {A : GL (Fin N) R}
    (e : Fin N ≃ ι) (f : R →+* P.O)
    (h : ∀ x, (f (τ₀ x)).val = τ (f x).val)
    (ha : Hermitian.gram τ₀ A.val = Hermitian.hyperbolicForm R N) :
    Nonempty (Frame d τ ι N) := by
  letI := d.absolute.toNormedField
  let L : GL ι P.O := Units.map (Matrix.reindexAlgEquiv P.O P.O e).toMonoidHom
    (GeneralLinearGroup.map f A)
  let B := P.embedGL L
  let j := P.O.subtype.comp f
  have he (x y) : B.val (e x) (e y) = j (A.val x y) := by
    change (f (A.val (e.symm (e x)) (e.symm (e y)))).val = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
    rfl
  obtain ⟨c,σ,hσ,k,hk⟩ := arrange j (τ:=τ) (τ₀:=τ₀) h he ha
  exact ⟨⟨B,⟨L,rfl⟩,k,c,σ,hσ,hk⟩⟩

open Panel.Place.Valuation

def model (D : PanelTopology P) (T : ResidueAction P)
    (F : Frame d T.τ ι N) :
    letI := D.top
    letI := D.ring
    Model (lattice P T.τ ι) (N/2) := by
  letI := D.top
  letI := D.ring
  letI : TopologicalSpace (Hermitian.subgroup T.τ ι) := inferInstance
  letI : IsTopologicalGroup (Hermitian.subgroup T.τ ι) := inferInstance
  letI := d.absolute.toNormedField
  letI := d.ultra
  let π := (T.uniformizer d).choose
  have hp := (T.uniformizer d).choose_spec
  exact
    { E := P.F
      π := π
      q := Panel.Place.Valuation.size P
      large := large P
      norm := hp.2
      residue := d.small_integer
      discrete := d.discrete
      star := T.τ
      fixed := hp.1
      isometric := T.isometry d
      N := N
      c := F.c
      σ := F.σ
      order := F.order
      ρ := image d T.τ F.basis F.index
      continuous := continuous_image d T.τ F.basis F.index D
      injective := faithful F.basis F.index T.τ
      full := full F.basis F.index T.τ F.σ F.paired
      compact := compact d T.τ F.basis F.index F.integral }

end Coordinates

end BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
end
