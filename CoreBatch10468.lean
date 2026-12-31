import CoreBatch10455
import CoreBatch10453
import CoreBatch10330
import CoreBatch10318
import CoreBatch10333


-- Positive.PreservingEveryBlockThroughTheDyadicDeterminantCorrection
section



/-! # The dyadic correction keeps all the prescribed inertia blocks on the same lattice -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
open Specialization
include E₀ in
omit [NumberField M] [NumberField N] in
theorem dyadic_at_all_places [Unique O] {q₀ : ℕ} (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.shift (u φ) S))
    (hε : Dwork.Hecke.Label X (cyclicPower K b.κ (-1)) (fun _ ↦ -1))
    (hp : p = 2) (hf : SinglePrime.FullInertia F p) (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₂ : 2 ≤ Fintype.card (Rows (D.JAny × Fin n) O))
    (hgood : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      GoodTraces e (twist r₀ μ) T)
    (hsemi : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Semisimple T.range)
    (Z : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Parameter T (epsilon K p).ker)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      A₀.polarized.attached Q' (e.comp ((inc R).comp b.κ)) T)
    (L₀ : Correspondence A₀)
    (hblocks : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver q₀ T) : PointAt q₀ A₀.polarized.models Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  letI : Nonempty (Rows (D.JAny × Fin n) O) := Fintype.card_pos_iff.mp (by omega)
  have h₀ := shift_lattice (hgood.before (κ := b.κ) E₀ hsemi Z) hp m₀
  let τ := μ * cyclicPower K b.κ (-(m₀:ℤ))
  let δ := τ.comp σ' * τ * ν
  have hδ (g : GK K) : τ (σ' g) * τ g * ν g = δ g := rfl
  have hl := Dwork.Hecke.center_label hu hε m₀
  obtain ⟨hu',hd'⟩ := Dwork.Hecke.centered_finiteness hz hin ho hc ht hl
    (det_precision h₀.model.reductions) h hδ
  obtain ⟨a₀,v,B,h₁,h₂',h₃⟩ := a.signed_lattice a' hx he hx' hw' hi hq hs hd m
    hb hW hJ hJ' h hδ hu' hd' (Dwork.Hecke.corrected_precision hm m₀) h₀
  obtain ⟨ψ',hψ⟩ := w.lifts_real (x := x') (show RealLift ψ (w.emb x') from hx'.symm ▸ hx)
  have hq' := h₁.pairing
  rw [seedFactor.trivial] at hq'
  have ht' := hgood.attach hT E₀ hsemi Z
  obtain ⟨_,h₄⟩ := ord_after_correction L₀ hp a'.real a'.nonreal a'.degree hψ hs h₂ hc
    ht' h₂' hq' (by rw [twist_pair]; exact h₃) W hf
  apply a₀.pointAt A₀.polarized.models b h₁ h₄
  rw [seedFactor.trivial]
  have hf₀ : FiniteChange (twist (twist r₀ μ) (cyclicPower K b.κ (-(m₀:ℤ)))) v := by
    rw [twist_pair]
    exact h₃
  exact InitialSource.with_blocks ht' (dyadic_centering hp hs hc) hf₀ hq'
    (hgood.every_block E₀ hsemi Z hblocks)
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TransportOfAllFurtherBlocksFromTheObservedFermatCompanion
section





/-! # The observed companion at every further place after coefficient enlargement and centering -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}


open Specialization
variable {E : Type u} [Field E] [CharZero E] {ℓ r : ℕ}
    {T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E}

set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
omit [NumberField M] [NumberField N] in
theorem at_the_observed_fibre [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (hℓ : 2 < ℓ)
    {bad : Set ℕ} (hr : Further 2 ℓ D'.m bad r)
    (h₂ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver 2 T₁)
    (h₃ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver r T₁) (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (W : FieldView F K)
    (hz : IsPrimitiveRoot ζ D'.m) (hh : IsPrimitiveRoot ξ D'.m)
    (hgeom : ∀ C : FermatChoice e₀ ζ ξ, ObservedFibre A₀ Y Q' σ'
      (fun g ↦ D₀.mat (d (Q'.emb g))) (D₀.mat (d x')) C ℓ T₁) :
    PointAt r A₀.polarized.models Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨C⟩ := choose_fermat e₀ a'.real a'.nonreal a'.degree hz hh
  cases hgeom C with
  | @fibre R _ κ i r₀ q ν μ _ B₀ _ e _ _ _ _ T hW hJ hJ' h hcomp hT =>
    obtain ⟨hreg,_,hblocks,_,_,⟨mp⟩⟩ :=
      hcomp.both_places E₀ (hp ▸ h₂) h₃ (hp ▸ hℓ.ne) hr.prime (hp ▸ hr.away) hr.aux
    obtain ⟨X,hX,ht,hu,hε,hgood,hsemi,⟨Z⟩⟩ := mp.identify E₀ κ a'.real a'.nonreal a'.degree
    have hin : Function.Injective (labels D' e₀) := (Dwork.exponent_inj D'.odd D'.size).comp e₀.injective
    have hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*(D'.r+2)+1 := by
      rw [rank_eq e₀]; unfold Dwork.Numbers.n; omega
    obtain ⟨S,g,j,hg,hl,hext,⟨l,⟨roots⟩⟩,large⟩ :=
      tame_enlargement (E₀.fields.extensions p Fact.out) e (Rows (D.JAny × Fin n) O)
    haveI : CharZero S.D := charZero_of_injective_ringHom hg
    haveI : CharP (ResidueField S.D) 2 :=
      charP_of_injective_ringHom (ResidueField.map g).injective 2
    let i' := (ResidueField.map g).comp i
    let b : CoefficientsAt Y S := ⟨i'.comp f,large,g.comp κ,l,roots⟩
    have ht' := move_label hX hext ht
    have hu' := move_label hX hext hu
    have hε' := move_label hX hext hε
    rw [determinant_over] at ht'
    rw [cyclic_over] at hε'
    have ht0 := hgood.extend hext
    rw [twist_over] at ht0
    have hq' : (GeneralLinearGroup.map g q).valᵀ = (GeneralLinearGroup.map g q).val :=
      congrArg g.mapMatrix hJ'
    refine a.dyadic_at_all_places (b := b) (i := i') (e := j) A₀ E₀ a' hx he hx' hw' hi hq hs hd m rfl
      (fun y ↦ reduced_over g (hW y)) (reduced_over g hJ) hq' (h.extend g)
      (sum_labels e₀) hin D'.odd hc ht' hu' hε' hp hf W (integral_over g mp.integral)
      (by omega) ht0 hsemi Z ?_ L₀ hblocks
    have he' : j.comp ((inc S).comp b.κ) = e.comp ((inc R).comp κ) :=
      RingHom.ext fun x ↦ hext (κ x)
    rw [he']
    exact hT hreg

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}


open Specialization
variable {E : Type u} [Field E] [CharZero E] {ℓ r : ℕ}
    {T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E}

set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
omit [NumberField M] [NumberField N] in
theorem at_the_observed_section [IsScalarTower F H K] [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (hℓ : 2 < ℓ)
    {bad : Set ℕ} (hr : Further 2 ℓ D'.m bad r)
    (h₂' : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver 2 T₁)
    (h₃ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver r T₁)
    (hh : RealBase H) (h₂ : Module.finrank H K = 2)
    (hi : (I.tower z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hz : IsPrimitiveRoot ζ₀ D'.m)
    (g : ObservationsAt A₀ Y Q' x' (fun y ↦ D₀.mat (d (Q'.emb y))) (D₀.mat (d x')) e₀
      (algebraMap N K ζ₀) ℓ T₁) : PointAt r A₀.polarized.models Y := by
  have hw : ∀ y, (W₀.tower w).emb y = W₀.emb (w.emb y) :=
    fun y ↦ (W₀.tower_emb w y).symm
  have hu : ∀ y, (I.tower z).emb y = I.emb (z.emb y) := fun y ↦ (I.tower_emb z y).symm
  have a' := a.dyadic_square hp hh a.nonreal.over h₂ hi hu hw hq
  obtain ⟨Ω,_,_,_,ξ,hξ,hg⟩ := g
  obtain ⟨σ',hσ⟩ := Q'.induced_action h₂ x'
  exact a.at_the_observed_fibre A₀ E₀ hp hf L₀ hℓ hr h₂' h₃ a' hx he hx' hw hu hq hσ hd m ((W₀.tower w).tower Q')
    (hz.map_of_injective (algebraMap N K).injective) hξ (hg σ' hσ)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheWholeAuxiliaryPrimeThroughPotentialAutomorphyAndBack
section




/-! # Both sets of inertia conditions after imposing the auxiliary automorphic extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}


open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Specialization

variable {Δ : Type u} [Group Δ] {u₁ u₂ : Δ}
  {G : Dwork.GeometricFibre D' (Rows (D.JAny × Fin n) O) k₁ u₁ u₂}
  {parameter : K} {bad : Set ℕ} {q₁ : ℕ}


set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
omit [NumberField N] [Algebra F H] [Algebra F K] [IsScalarTower F L H] in
theorem through_observed_companions [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (hl : 2 < ℓ)
    (hq₁ : Further 2 ℓ D'.m bad q₁) (ht : Signs 2 ℓ q₁ parameter)
    (hi : (I.tower z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hz : IsPrimitiveRoot ζ₀ D'.m)
    (g : GeometricComparison Λ A₀ Y Q' x' (D₀.mat ∘ d) e₀ (algebraMap N K ζ₀) ℓ t₁ G parameter)
    (A₀' : PotentialTheorem Λ)
    (hR : RealBase H) (hD : Module.finrank H K = 2)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1)
    (hno : ∀ ξ : K, ¬ IsPrimitiveRoot ξ ℓ)
    (hb : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      CyclotomicSimple ℓ t₁) :
    PointAt q₁ A₀.polarized.models Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨C,hC,hg,hc⟩ := next_avoidance (I.tower z) Y.prior.finite
  cases g with
  | fibre κ j r a₁ hinf hfb =>
    have hel := a₁.eligible hR a.nonreal.over hD hℓ hs hno hb
    obtain ⟨he₂,he₃⟩ := hinf.pair hl hq₁ ht
    cases A₀' hel C hC hg with
    | @extend A B _ _ _ _ _ _ _ V₂ Z₂ Q₂ hr h₂ hQ hZ ha =>
      letI : Algebra L A := ((algebraMap H A).comp (algebraMap L H)).toAlgebra
      letI : IsScalarTower L H A := IsScalarTower.of_algebraMap_eq' rfl
      letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
      letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq' rfl
      letI : Algebra F B := ((algebraMap A B).comp (algebraMap F A)).toAlgebra
      letI : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq' rfl
      letI : Algebra N B := ((algebraMap K B).comp (algebraMap N K)).toAlgebra
      letI : IsScalarTower N K B := IsScalarTower.of_algebraMap_eq' rfl
      letI : Algebra M B := ((algebraMap K B).comp (algebraMap M K)).toAlgebra
      letI : IsScalarTower M K B := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower M N B := IsScalarTower.of_algebraMap_eq fun t ↦ by
        rw [IsScalarTower.algebraMap_apply M K B,IsScalarTower.algebraMap_apply M N K]; rfl
      have hu : (I.tower (z.tower Z₂)).subfield.fieldRange ⊓ Y.prior.avoid = ⊥ :=
        (I.tower z).avoids_tower Z₂ hi hZ hc
      obtain ⟨φ,hφ⟩ := w.lifts_real (x := x') (by rwa [hx'])
      obtain ⟨y,φ₂,hφ₂,hy⟩ := V₂.choose_lift hφ hr
      have hw : (w.tower V₂).emb y = x := by rw [← w.tower_emb,hy,hx']
      have hsq (u : GK B) : Q.emb ((z.tower Z₂).emb u) = (w.tower V₂).emb (Q₂.emb u) := by
        rw [← z.tower_emb,← w.tower_emb,hq,hQ]
      have hpr (u : GK A) : pr ((d.comp V₂.emb) u) = (w.tower V₂).emb u :=
        (hd _).trans (w.tower_emb V₂ u)
      have hm : Lift D₀ (Y.want ((a.source hx he).pull pr) f)
          ((d.comp V₂.emb).comp Q₂.emb) (d.comp V₂.emb y) := by
        have hj : (d.comp V₂.emb).comp Q₂.emb = (d.comp Q'.emb).comp Z₂.emb := by
          ext u : 1
          simp only [MonoidHom.comp_apply,hQ]
        rw [hj,MonoidHom.comp_apply,hy]
        exact m.restrict Z₂.emb Z₂.continuous
      apply a.at_the_observed_section A₀ E₀ hp hf L₀ hl hq₁
        (he₂.restrict Z₂) (he₃.restrict Z₂) hr h₂ hu hx he hw hsq hpr hm (e₀ := e₀) hz
      simp only [MonoidHom.comp_apply,hy,← hQ,IsScalarTower.algebraMap_apply N K B]
      exact hfb V₂ Z₂ Q₂ hr h₂ hQ ha y φ₂ hφ₂ hy
  
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SimultaneousAvoidanceAndEveryProlongationAtTheDyadicSpecialization
section





/-! # Imposing an additional finite set of excluded primes in the same curve specialization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}


open Specialization
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
theorem from_marked_section [Unique O] (hf' : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (avoid : Set ℕ) (havoid : avoid.Finite)
    (MB : Approximation.{u}) (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component ((a.source hx he).pull pr)) (U₀.comp pr) hn}
    (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (lc : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    {B₀ : AlgebraicField N} (hB : FiniteDimensional N B₀)
    (shears : ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ B₀ = ⊥ → CyclotomicConditions ℓ ((U₀.comp Q.emb).comp Z.emb))
    (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
    (d : DyadicCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z) :
    ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ avoid) ∧ PointAt q A₀.polarized.models Y := by
  obtain ⟨B,hf,hg,hb⟩ := I.both_avoid Q a.first Y.prior.finite hB a.degree a.nonreal
  obtain ⟨ht,h₀,_⟩ := a.signed hx he
  cases d with
  | curve T bad hbad fibres =>
    have hl : 2 < ℓ := by omega
    obtain ⟨r,H,_,_,_,_,w,P',hr,hw,hq₁,hsigns⟩ :=
      T.specialize MB a.real (odd_rank e₀) (a.zero_negative hx he Z.proj)
        Fact.out hl hf hg (hbad.union havoid)
    refine ⟨r,⟨hq₁.prime,hq₁.odd,hp.symm ▸ hq₁.away,fun h ↦ hq₁.fresh (.inr h)⟩,?_⟩
    obtain ⟨x',φ,hφ,hx'⟩ := w.choose_lift hx hr
    obtain ⟨K,_,_,_,_,_,_,_,Q',z,hd,hq⟩ := Q.cm_join w a.degree a.nonreal hφ
    letI : Algebra M K := Algebra.compHom K (algebraMap M N)
    letI : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let P₀ := T.sectionAt w P'
    obtain ⟨h₁,h₂⟩ := hb H K z w Q' hq hd (show RealLift ψ (w.emb x') by rwa [hx']) hw
    obtain ⟨⟨m⟩,_,hno,habs⟩ := Y.dyadic_specialize _ f pr P₀ lc hℓ ht h₀ hx' hq (shears K z h₁)
    have hc := fibres w z Q' hr hd hq P' hsigns.auxiliary x' φ hφ hx'
    exact a.through_observed_companions A₀ E₀ hp hf' L₀ hl hq₁ (hsigns.over K) h₂ hx he hx'
      hq P₀.square m hz hc A hr hd hℓ hs hno habs
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000


open Specialization
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
theorem from_marked_geometry [Unique O] (hf' : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (avoid : Set ℕ) (havoid : avoid.Finite)
    (MB : Approximation.{u}) (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    (hF : Module.finrank F N + 1 < ℓ)
    (hL : Nat.card k₁ = ℓ) (U₁ : GK F →* (Two k₁)ˣ) (hu : IsLocallyConstant U₁)
    (hU : Function.Surjective U₁) (hdet : ∀ g, (U₁ g).val.det = 1 ↔ epsBar F ℓ g = 1)
    (h₂ : Nat.card (ResidueField U.D.D) = 2^s₀) (hpos : 0 < s₀)
    (hc : D'.n*(2^s₀-1) ∣ 2^D'.d-1) (hk : Nat.card (ResidueField k) = 2^(2*D'.d))
    (K₂ : Dwork.Kantor (Rows (D.JAny × Fin n) O) (ResidueField k))
    (Kp : Dwork.PrimeKantor (Rows (D.JAny × Fin n) O) k₁ ℓ)
    (hpr : Continuous pr)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
    (points : ∀ (b₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (h₀ : 2*D'.r+4 < Nat.card k₁)
      (E : EllipticTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      DyadicCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z) :
    ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ avoid) ∧ PointAt q A₀.polarized.models Y := by
  obtain ⟨ha,hy⟩ := a.continuous hx he
  obtain ⟨_,hn,_⟩ := a.signed hx he
  obtain ⟨b₀,h₀,E,lc,⟨C⟩⟩ := Y.dyadic_cover _ f pr Z (U₁.comp W₀.emb)
    (hu.comp_continuous W₀.continuous) h₂ hpos hc hk hL hℓ K₂ Kp hpr ha hy hn hx.square
  obtain ⟨B,hB,_,hkeep⟩ := preserve_shears (W₀.tower Q) hL hF U₁ hU hu hdet
  apply a.from_marked_section A₀ E₀ hf' L₀ avoid havoid MB A hp hx he hℓ hs hz C lc hB _ Z (points b₀ h₀ E C)
  intro K _ _ _ Z' hZ'
  have hw : ((U₁.comp W₀.emb).comp Q.emb) = U₁.comp (W₀.tower Q).emb := by
    ext y : 1
    exact congrArg U₁ (W₀.tower_emb Q y)
  rw [hw]
  exact hkeep K Z' hZ'

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
