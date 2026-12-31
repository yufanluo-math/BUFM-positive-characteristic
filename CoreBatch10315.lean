import CoreBatch10282
import CoreBatch00357
import CoreBatch00248
import CoreBatch10258
import CoreBatch10310
import CoreBatch10283
import CoreBatch10048
import CoreBatch00300
import BUFM.FinePoint
import CoreBatch10261
import CoreBatch10262


-- Positive.TwistInComparison
section



/-! # Integer grading and Tate twist in filtered comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000

variable [Fintype S] {n : ℕ}

/-- The Hodge filtration in a chosen isocrystal basis before twisting. -/
structure RawFiltration (E : Type u) [Field E] (n : ℕ) where
  D : ℤ → Submodule E (Fin n → E)
  decreasing : Antitone D

def RawFiltration.shifted (F : RawFiltration E n) (k : ℤ)
    (h : ∀ j : ℕ, finrank E (F.D (j-k)) = n-j) : Filtration E n where
  D j := F.D (j-k)
  mono := by
    intro i j hij
    exact F.decreasing (by omega)
  dim := h

/-- The filtered comparison in any chosen Frobenius eigenbasis,
with the same Tate shift on Frobenius and on the filtration. -/
structure TwistedComparison (S : Type u) [Fintype S]
    (ν : Slope E q) (z : Fin (Fintype.card ι) → E)
    (T : G →* GL ι E) where
  F : S → RawFiltration E (Fintype.card ι)
  comparison : ∀ (k : ℤ) (a : ℕ → E),
    (∀ i : Fin (Fintype.card ι), a i.val = z i * (q : E)^k) →
    ∀ B : S → Filtration E (Fintype.card ι), (∀ s j, (B s).D j = (F s).D (j-k)) →
      Nonempty (FilteredCrystal B ν a T)

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.WholeFiltrationRank
section



/-! # The induced filtration on a Frobenius frame has the required multiplicities -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Graded
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
open Bundle
variable {E I J W H : Type u} [Field E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] [CommGroup H] [Fintype H]
    {r : H →* Matrix W W E} {b : I → (H →* Eˣ)} {χ : H →* Eˣ} {c : E}
set_option maxHeartbeats 2800000

open PositiveBG.AtCoefficient
variable (Y : Eigenframe r (RingHom.id E) b) (w : I → ℤ)

def filtration (U : Matrix W J E) (d : J ≃ Fin (Fintype.card J)) :
    RawFiltration E (Fintype.card J) where
  D j := Submodule.map (LinearEquiv.funCongrLeft E E d.symm).toLinearMap (slice (Y.L * U) w j)
  decreasing := by
    intro j k hj
    apply Submodule.map_mono
    intro v hv i hi
    exact hv i (lt_of_lt_of_le hi hj)

theorem filtered_dimension (hc : c * (Fintype.card H : E) = 1)
    (F : Frame (part r χ c) J) (d : J ≃ Fin (Fintype.card J)) (j : ℤ) :
    finrank E ((filtration Y w F.U d).D j) =
      (univ.filter fun i ↦ b i = χ ∧ j ≤ w i).card := by
  let e := LinearEquiv.funCongrLeft E E d.symm
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (slice (Y.L * F.U) w j)).finrank_eq.symm.trans (dimension w (inDegrees Y hc F) j)

end BUFM.Dwork.DualPair.Integral.Graded

end
end


-- Positive.FermatPeriodLines
section


/-! # Weak admissibility on every Fermat character line from the whole object -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet Periods.Weil Finset
namespace AtCoefficient.Origin
variable {E S I : Type u} [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3200000

namespace Object
variable (D : Object ν z b)

theorem weak_line (hz : ∀ t, z t ≠ 0) (i : I) : D.Y.WeaklyAdmissible (D.block {i}) := by
  apply D.Y.from_ambient D.weak (D.stable _)
  rw [D.total_hodge,D.total_newton hz,sum_singleton,sum_singleton,D.balance hz i]

def line (hz : ∀ t, z t ≠ 0) (i : I) : LineComparison S ν (z i) (fun x ↦ b x i) where
  Y := D.Y.restrict _ (D.weak_line hz i).1
  weak := Underlying.weak_restrict (D.weak_line hz i)
  hodge := by
    change D.Y.tH (Submodule.map (D.block {i}).subtype ⊤) = _
    rw [Submodule.map_subtype_top,D.total_hodge,sum_singleton]
  newton := by
    change D.Y.tN (Submodule.map (D.block {i}).subtype ⊤) = _
    rw [Submodule.map_subtype_top,D.total_newton hz,sum_singleton]

end Object

end AtCoefficient.Origin
end BUFM.PositiveBG

end
end


-- Positive.InertiaOnTheTorus
section



/-! # Local reciprocity on the torus of the integral ordinary group -/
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

open Rectangle

def inertiaUnits (r : LocalUnits X) (k : X.t) : inertia (L.w k) →* (panels X k).Oˣ :=
  (unitsCopy (L.primes k).val).toMonoidHom.comp (r k).δ

def fieldUnits (r : LocalUnits X) (k : X.t) : inertia (L.w k) →* (panels X k).Fˣ :=
  (panels X k).unitEmbed.comp (inertiaUnits r k)

omit [DecidableEq X.WeightIndex] in
theorem inertia_onto (r : LocalUnits X) (k : X.t) : Function.Surjective (inertiaUnits r k) :=
  (unitsCopy _).surjective.comp (r k).quotient.surjective

omit [DecidableEq X.WeightIndex] in
theorem order_zero (r : LocalUnits X) (k : X.t) (g : inertia (L.w k)) :
    (panelVal (L.primes k).val).order (fieldUnits r k g) = 0 :=
  (panelVal _).zero_units _

omit [DecidableEq X.WeightIndex] in
theorem units_range (r : LocalUnits X) (k : X.t) (u : (panels X k).Fˣ)
    (hu : (panelVal (L.primes k).val).order u = 0) :
    ∃ g, fieldUnits r k g = u := by
  obtain ⟨x,hx⟩ := (panelVal _).preimage hu
  obtain ⟨g,rfl⟩ := inertia_onto r k x
  exact ⟨g,hx⟩

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SingleUnitEmbedding
section


/-! # A single local diamond as an embedded diagonal unit -/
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

open Rectangle
open scoped Classical

omit [DecidableEq X.WeightIndex] in
theorem convert_single (k : X.t) (i : Fin (Fintype.card ι)) (x : inertia (L.w k))
    (v : X.t) (z : ι) :
    convertUnits (orderIndex ι) r (Pi.mulSingle (k,i) x) v z =
      inertiaUnits r v ((Pi.mulSingle (f:=fun j : X.t × Fin (Fintype.card ι) ↦ inertia (L.w j.1))
        (k,i) x) (v,orderIndex ι z)) := rfl

omit [DecidableEq X.WeightIndex] in
theorem single_units (k : X.t) (i : Fin (Fintype.card ι)) (x : inertia (L.w k)) :
    (representative (frames X) ht
      (convertUnits (orderIndex ι) r (Pi.mulSingle (k,i) x))).val =
    (Panel.enter (panels X) ι k) (axis (frames X k).e i (fieldUnits r k x)) := by
  apply funext
  intro (v : X.t)
  change (panels X v).torus (convertUnits (orderIndex ι) r (Pi.mulSingle (k,i) x) v) =
    Pi.mulSingle (f:=Panel.localGL (panels X) ι) k (axis (frames X k).e i (fieldUnits r k x)) v
  by_cases hv : v = k
  · subst v
    rw [Pi.mulSingle_eq_same]
    refine Eq.trans ?_ (Panel.Place.torus_single (frames X k).e i (inertiaUnits r k x))
    apply congrArg (panels X k).torus
    funext z
    rw [convert_single]
    change _ = if orderIndex ι z = i then _ else _
    by_cases hz : orderIndex ι z = i
    · rw [hz,Pi.mulSingle_eq_same,if_pos rfl]
    rw [Pi.mulSingle_eq_of_ne (show (k,orderIndex ι z) ≠ (k,i) from
      fun e ↦ hz (congrArg Prod.snd e)),if_neg hz,map_one]
  rw [Pi.mulSingle_eq_of_ne (f:=Panel.localGL (panels X) ι) hv]
  refine Eq.trans ?_ ((panels X v).torus_one (ι:=ι))
  apply congrArg (panels X v).torus
  funext z
  rw [convert_single,Pi.mulSingle_eq_of_ne (show (v,orderIndex ι z) ≠ (k,i) from
    fun e ↦ hv (congrArg Prod.fst e)),map_one]

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InverseHalfModulus
section


/-! # The positive inverse half power of the idelic norm -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

def positiveRoot : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((Real.sqrt ‖z.val‖ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr z.ne_zero)).ne')
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [norm_mul,Real.sqrt_mul (norm_nonneg x.val)])

theorem norm_abs (r : ℚˣ) :
    ‖(rationalUnits ℂ (normAbs r)).val‖ = ‖(rationalUnits ℂ r).val‖ := by
  change ‖algebraMap ℚ ℂ (normAbs r).val‖ = ‖algebraMap ℚ ℂ r.val‖
  unfold normAbs
  split
  · rw [Units.val_neg,map_neg,norm_neg]
  rfl

def invHalf (D : QuadraticData F J) :=
  (positiveRoot.comp ((rationalUnits ℂ).comp D.upstairs))⁻¹

namespace Coordinates

theorem principal_half (C : Coordinates F L) (ha : Orientation C.c a) (x : Lˣ) :
    invHalf C.fieldData (diagonal L x) = radius (infinityValue a x) := by
  let D := C.fieldData
  obtain ⟨y,hy⟩ := norm_descends C.real x
  obtain ⟨z,hz,_,hm⟩ := D.norms (diagonal L x)
  rw [D.equiv,← map_mul,← hy,← D.embedded] at hz
  have he : z = diagonal F y := C.injective hz
  rw [he,D.absolute] at hm
  change (positiveRoot (rationalUnits ℂ (D.upstairs (diagonal L x))))⁻¹ = _
  rw [← hm,map_inv,map_inv,inv_inv]
  apply Units.ext
  change ((Real.sqrt ‖(rationalUnits ℂ (normAbs (signedNorm F y))).val‖:ℝ) : ℂ) =
    ((‖(infinityValue a x).val‖ : ℝ):ℂ)
  have hd := C.real.real_value ha y
  rw [pow_one,hy,map_mul] at hd
  rw [norm_abs,← hd, Units.val_mul,norm_mul,conj_value C.real,Complex.norm_conj,
    ← sq,Real.sqrt_sq (norm_nonneg _)]

end Coordinates

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMIntegralExponents
section


/-! # Integral exponents on both branches of the parity correction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

theorem constant_type (h : RealPart F J) (ha : Orientation J a) (m : ℤ) (x : Lˣ) :
    monomial (fun _ : L →ₐ[ℚ] ℂ ↦ m) x = radius (infinityValue a x) ^ (2*m) := by
  rw [zpow_mul, zpow_ofNat, monomial_norm h ha]
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val,monomial_eval,monomial_eval, ← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro τ _
  rw [zpow_one]

theorem inclined_type (h : RealPart F J) (ha : Orientation J a) (m : ℤ) (x : Lˣ) :
    monomial (fun τ ↦ (a τ:ℤ) + m) x =
      phase a x * radius (infinityValue a x) ^ (2*m+1) := by
  rw [phase,MonoidHom.comp_apply,show ∀ z, angular z = z / radius z from fun _ ↦ rfl,
    zpow_add,zpow_one,mul_comm (_^(_ : ℤ)),← mul_assoc,div_mul_cancel,
    ← constant_type h ha]
  apply Units.ext
  rw [Units.val_mul,infinityValue,monomial_eval,monomial_eval,monomial_eval,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ zpow_add₀ ((map_ne_zero _).mpr x.ne_zero) _ _

def shiftWeight (J : L ≃ₐ[ℚ] L) (a : (L →ₐ[ℚ] ℂ) → ℕ) (d : ℤ)
    (τ : L →ₐ[ℚ] ℂ) : ℤ :=
  ((if 2 ∣ d then 0 else sign J a τ) - d) / 2

theorem even (J : L ≃ₐ[ℚ] L) (a : (L →ₐ[ℚ] ℂ) → ℕ) {d : ℤ} (hd : 2 ∣ d) :
    shiftWeight J a d = fun _ ↦ (-d)/2 := by
  ext τ
  rw [shiftWeight, if_pos hd, zero_sub]

theorem odd (ha : Orientation J a) {d : ℤ} (hd : ¬ 2 ∣ d) :
    shiftWeight J a d = fun τ ↦ (a τ:ℤ) + (-d-1)/2 := by
  funext τ
  rw [shiftWeight,if_neg hd,sign]
  have := ha τ
  omega

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.EffectiveCMCharacters
section


/-! # Finite characters for the cuspidal twist and its algebraic correction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

namespace Coordinates

variable (C : Coordinates F L) (ha : Orientation C.c a) {q : ℕ} (f : (C.model ha).Choice q)

def twist (d : ℤ) : Ideles L →* ℂˣ :=
  if 2 ∣ d then 1 else f.f

def correction (d : ℤ) : Ideles L →* ℂˣ :=
  (C.twist ha f d)⁻¹ * (zpowGroupHom (-d)).comp (invHalf C.fieldData)

theorem twist_conjugate (d : ℤ) (t : Ideles L) :
    C.twist ha f d (C.fieldData.action t) * C.twist ha f d t = 1 := by
  unfold twist
  split
  · simp
  exact f.conjugate t

theorem principal_correction (d : ℤ) (x : Lˣ) :
    C.correction ha f d (diagonal L x) = monomial (shiftWeight C.c a d) x := by
  rw [correction,MonoidHom.mul_apply,MonoidHom.inv_apply,MonoidHom.comp_apply,
    zpowGroupHom_apply,C.principal_half ha]
  by_cases hd : 2 ∣ d
  · rw [twist,if_pos hd,MonoidHom.one_apply,inv_one,one_mul,even _ _ hd,
      constant_type C.real ha, show 2 * (-d/2) = -d by omega]
  have he : f.f (diagonal L x) = (phase a x)⁻¹ := f.infinity x
  rw [twist,if_neg hd]
  erw [he,inv_inv,odd ha hd,inclined_type C.real ha,
    show 2*((-d-1)/2)+1 = -d by omega]

theorem corrected_value (d : ℤ) (t : Ideles L) :
    C.correction ha f d t =
      (C.twist ha f d t)⁻¹ * (invHalf C.fieldData t ^ d)⁻¹ := by
  rw [correction,MonoidHom.mul_apply,MonoidHom.inv_apply,MonoidHom.comp_apply,
    zpowGroupHom_apply,zpow_neg]

end Coordinates

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMCorrectionContinuity
section


/-! # Local constancy and unramifiedness of the two finite characters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

namespace Coordinates

variable (C : Coordinates F L) (ha : Orientation C.c a) {q : ℕ} (f : (C.model ha).Choice q)

theorem trivial_half {q : ℕ} (u : Ideles L) (hu : u ∈ C.fieldData.ray q) :
    invHalf C.fieldData u = 1 := by
  let D := C.fieldData
  obtain ⟨y,hy,_,hm⟩ := D.norms u
  have hb : D.base y ∈ D.ray q := hy.symm ▸
    (D.ray q).mul_mem (D.stable q _ hu) hu
  have h : D.upstairs u = 1 := hm.symm.trans (D.conductor q _ hb).2
  change (positiveRoot (rationalUnits ℂ (D.upstairs u)))⁻¹ = 1
  rw [h,map_one,map_one,inv_one]

theorem smooth_half : IsLocallyConstant (invHalf C.fieldData) := by
  letI := top_ideles L
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : ContinuousAt (fun y ↦ y / x) x := by
    simp only [div_eq_mul_inv]
    exact (continuous_id.mul continuous_const).continuousAt
  have ho := C.fieldData.opened 2
  filter_upwards [ht.preimage_mem_nhds (ho.mem_nhds
    (by simp; exact (C.fieldData.ray 2).one_mem))] with y hy
  exact div_eq_one.mp ((map_div (invHalf C.fieldData) y x).symm.trans
    (C.trivial_half (q:=2) _ hy))

theorem smooth_twist (d : ℤ) : IsLocallyConstant (C.twist ha f d) := by
  unfold twist
  split
  · exact IsLocallyConstant.one
  exact f.localFinite

theorem smooth_correction (d : ℤ) : IsLocallyConstant (C.correction ha f d) :=
  (C.smooth_twist ha f d).inv.mul (C.smooth_half.comp (zpowGroupHom (-d)))

theorem trivial_twist (d : ℤ) (v : Place F) (hv : Primes.below v ≠ q)
    (u : Ideles L) (hu : u ∈ C.U v) : C.twist ha f d u = 1 := by
  unfold twist
  split
  · rfl
  exact f.unramified v hv u hu

theorem trivial_correction (h : q.Prime) (d : ℤ) (v : Place F) (hv : Primes.below v ≠ q)
    (u : Ideles L) (hu : u ∈ C.U v) : C.correction ha f d u = 1 := by
  rw [C.corrected_value, C.trivial_twist ha f d v hv u hu,
    C.trivial_half _ (C.away q h v hv hu), one_zpow, inv_one, one_mul]

end Coordinates

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ArchOnTheCMField
section






/-! # Complex conjugation on the specified copy of the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

open PlaceRing.Split
open SinglePlace.BaseChange.Conjugation
variable {W : FieldView F L} {S : Set (Place F)} {T : Type u} {M : Catalogue S T}
    {v : Place F} {w : RootIdeal F} (hw : Above w v)

omit [NumberField F] in
theorem on_field (W : FieldView F L) (M : Catalogue S T) (hj : ActsAsConjugation J)
    (x : L) : actOn (arch M) (W.subfield x) = W.subfield (J x) := by
  obtain ⟨φ,_,hc⟩ := (M.real.lift M.real.arch).lift
  apply φ.injective
  exact (hc _).trans (hj (φ.comp W.subfield.toRingHom) x).symm

omit [NumberField F] in
theorem on_inverse (W : FieldView F L) (M : Catalogue S T) (hj : ActsAsConjugation J)
    (x : L) : actOn (arch M)⁻¹ (W.subfield x) = W.subfield (J.symm x) := by
  apply (actOn (arch M)).injective
  rw [on_field W M hj (J.symm x),J.apply_symm_apply]
  exact (actOn (arch M)).apply_symm_apply _

omit [NumberField F] [NumberField L] in
theorem contract (W : FieldView F L) (x : 𝓞 L) :
    x ∈ (overRoot hw W).val ↔
      W.integers.symm (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) x) ∈ w := by
  have ha : Above (W.transfer w) (overRoot hw W) := (W.transfer_above hw).choose_spec
  rw [(FieldView.above_contract_iff ha.1).mp ha]
  rfl

omit [NumberField F] in
theorem swap (W : FieldView F L) (M : Catalogue S T) (hj : ActsAsConjugation J) :
    overRoot (moved_above hw (arch M)⁻¹) W =
      moved J.toRingEquiv (overRoot hw W) := by
  apply Subtype.ext
  ext x
  change x ∈ (overRoot _ W).val ↔
    (onIntegers J.toRingEquiv).symm x ∈ (overRoot hw W).val
  rw [contract,contract]
  change ringAt (arch M)⁻¹ _ ∈ w ↔ _
  exact iff_of_eq (congrArg (· ∈ w) (Subtype.ext (on_inverse W M hj x.val)))

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.DyadicSupply
section


/-! # Recovering the automorphic realization in the dyadic branch -/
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

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})
omit [NumberField M] [NumberField N] in
theorem dyadic_supply [Unique O] (a' : Realization Y I' Q' W')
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
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          InitialPeriods e b.κ (Dwork.Correction.twist r₀ μ))
    (hw : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          A₀.realizes Q' b.κ (twist r₀ μ))
    (G : LevelObligation A₀ E₀ Y) : Supplied E₀ Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨a₀,v,B,h₁,h₂,h₃⟩ := a.of_standard_periods a' hx he hx' hw' hi hq hs hd m hb
    hW hJ hJ' h hz hin ho hc ht hu hε hp hf W hm h₀
  apply a₀.from_source A₀ E₀ b h₁ h₂ G
  apply A₀.of_twist (ξ := cyclicPower K b.κ (-(m₀:ℤ))) hw _ _ h₁.pairing
  · rw [seedFactor.trivial]
    exact dyadic_centering hp hs hc
  rw [twist_pair]
  exact h₃


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicFibre
section


/-! # Dwork data before the normalization of the dyadic branch -/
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

variable (A₀ : InitialSource.{u}) (E₀ : Arithmetic.{u})

inductive DyadicFibre (A₀ : InitialSource.{u}) (Y : D.LaunchAny P J c 1 O) : Prop
  | point {N : Type u} [Field N] [NumberField N]
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    {x : GK L} {ψ : L →+* ℂ}
    (a : Realization Y I Q W₀)
    {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

{k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ : GK K →* R.Dˣ}
    [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}
    (a' : Realization Y I' Q' W')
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
    (W : FieldView F K)
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          InitialPeriods e b.κ (Dwork.Correction.twist r₀ μ))
    (hw : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          A₀.realizes Q' b.κ (twist r₀ μ))

omit [NumberField M] in
theorem DyadicFibre.supply [Unique O] (hp : p = 2) (hf : SinglePrime.FullInertia F p)
    (G : LevelObligation A₀ E₀ Y) (H₀ : DyadicFibre A₀ Y) : Supplied E₀ Y := by
  cases H₀ with
  | point a a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht hu hε W hm h₀ hw =>
    exact a.dyadic_supply A₀ E₀ a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hz hin ho hc ht
      hu hε hp hf W hm h₀ hw G


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.JointFibres
section




/-! # The two fibres and the unprojected spaces in the positive-characteristic theorem -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization

def OddFibres (A₀ : InitialSource.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), OddFibre A₀ Y

def DyadicFibres (A₀ : InitialSource.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        DyadicFibre A₀ Y


def OddLevels (A₀ : InitialSource.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), LevelObligation A₀ E Y

def DyadicLevels (A₀ : InitialSource.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        LevelObligation A₀ E Y



variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : InitialSource.{u}) (A : OddFibres A₀) (B : DyadicFibres A₀)
    (G : OddLevels A₀ E) (H : DyadicLevels A₀ E)
include L T A B G H

theorem torsion_of_fibres : Torsion.{u,u} := by
  apply torsion_of_points E L T
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact OddFibre.supply Y A₀ E hp hn hc hf (G p n hp hn F hF hf φ c hc U V P Y)
      (A p n hp hn F hF hf φ c hc U V P Y)
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact DyadicFibre.supply A₀ E hp hf (H p n hp hn F hF hf φ c hc U V P Z hi hr Y)
    (B p n hp hn F hF hf φ c hc U V P Z hi hr Y)

theorem away_of_fibres : Unramified.{u,u} :=
  away (torsion_of_fibres E L T A₀ A B G H)

end BUFM.PositiveBG

end
end
