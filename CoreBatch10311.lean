import CoreBatch10307
import CoreBatch00282
import CoreBatch10258
import CoreBatch10282
import CoreBatch00351
import CoreBatch00136
import CoreBatch00295
import BUFM.GroupRingCharacters
import CoreBatch00121
import CoreBatch00301


-- Positive.TransportAcrossReversal
section


/-! # Reversal turns the two possible transports of a character space into one action -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}

namespace Reversal
variable (R : Reversal ρ χ) (j : (ι → E) ≃ₗ[E] Diamond.weight (linear ρ) χ)

omit [Fintype α] in
theorem transfer (g : Matrix V V E) (t : Matrix ι ι E) (hg : g * R.J = R.J * g)
    (ht : g * column j = column j * t ∨ g * column j = R.J * (column j * t)) :
    R.inclusion j * t = g * R.inclusion j := by
  have hc : g * (1 + R.J) = (1 + R.J) * g := by
    rw [mul_add,mul_one,hg,add_mul,one_mul]
  have hr : (1 + R.J) * R.J = 1 + R.J := by rw [add_mul,one_mul,R.square,add_comm]
  rw [inclusion,Matrix.mul_assoc,← Matrix.mul_assoc g,hc,Matrix.mul_assoc]
  rcases ht with he|he
  · rw [he]
  rw [he,← Matrix.mul_assoc _ R.J,hr]

theorem in_coordinates [CharZero E] (g : Matrix V V E) (t : Matrix ι ι E)
    (hg : g * R.J = R.J * g)
    (ht : g * column j = column j * t ∨ g * column j = R.J * (column j * t)) :
    (R.frame j).U * t = g * (R.frame j).U := R.transfer j g t hg ht

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end


-- Positive.GaloisStableRealProjector
section


/-! # Commutation of the real projector with the arithmetic action -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
namespace Reversal
variable (R : Reversal ρ χ)

theorem cut_part (ρ : α →* Matrix V V E) (χ : α →* Eˣ) :
    cut ρ χ = part ρ χ (Fintype.card α : E)⁻¹ := by
  rw [cut,part,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  rw [smul_smul,div_eq_inv_mul]
  rfl

theorem sum_stable (G : Matrix V V E) {d : ℤ}
    (he : ∀ h, G * ρ h = ρ (if d = 1 then h else h⁻¹) * G) :
    G * (cut ρ χ + cut ρ χ⁻¹) = (cut ρ χ + cut ρ χ⁻¹) * G := by
  have inv2 : χ⁻¹⁻¹ = χ := by ext g; simp
  rw [cut_part,cut_part,mul_add,Dwork.DualPair.Integral.transport χ _ he,
    Dwork.DualPair.Integral.transport χ⁻¹ _ he,inv2]
  split <;> rw [add_mul]
  exact add_comm _ _

theorem stable (G : Matrix V V E) (hc : G * R.J = R.J * G) {d : ℤ}
    (he : ∀ h, G * ρ h = ρ (if d = 1 then h else h⁻¹) * G) :
    G * R.idempotent = R.idempotent * G := by
  have hh : G * (1 + R.J) = (1 + R.J) * G := by rw [mul_add,mul_one,hc,add_mul,one_mul]
  rw [idempotent,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,hh,
    Matrix.mul_assoc,sum_stable G he,Matrix.mul_assoc]

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end


-- Positive.SelfAdjointRealProjector
section


/-! # Self-adjointness of the symmetric pair of character projectors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
namespace Reversal
variable (R : Reversal ρ χ)

theorem flipped_cut (T : Matrix V V E) (b : α ≃ α)
    (h : ∀ g, ρ g * T = T * ρ (b g)) (e : ∀ g, χ (b g) = χ g⁻¹) :
    cut ρ χ * T = T * cut ρ χ⁻¹ := by
  rw [cut,cut,Matrix.sum_mul,Matrix.mul_sum]
  refine Fintype.sum_equiv b _ _ (fun g ↦ ?_)
  rw [Matrix.smul_mul,Matrix.mul_smul,h]
  change ((χ g⁻¹).val / _) • _ = ((χ⁻¹ (b g)⁻¹).val / _) • _
  rw [MonoidHom.inv_apply,map_inv χ (b g),inv_inv,e]

theorem sum_reversed (b : α ≃ α) (h : ∀ g, ρ g * R.J = R.J * ρ (b g))
    (e : ∀ g, χ (b g) = χ g⁻¹) :
    (cut ρ χ + cut ρ χ⁻¹) * R.J = R.J * (cut ρ χ + cut ρ χ⁻¹) := by
  have ei : ∀ g, χ⁻¹ (b g) = χ⁻¹ g⁻¹ := by
    intro g
    rw [MonoidHom.inv_apply,e,MonoidHom.inv_apply]
  have inv2 : χ⁻¹⁻¹ = χ := by ext g; simp
  rw [add_mul,mul_add,flipped_cut _ b h e,flipped_cut _ b h ei,inv2,add_comm]

theorem sum_adjoint (J : Matrix V V E) (hc : ∀ g, (ρ g)ᵀ * J * ρ g = J) :
    (cut ρ χ + cut ρ χ⁻¹)ᵀ * J = J * (cut ρ χ + cut ρ χ⁻¹) := by
  have inv2 : χ⁻¹⁻¹ = χ := by ext g; simp
  rw [cut_part,cut_part,transpose_add,add_mul,mul_add,adjoint χ _ hc,
    adjoint χ⁻¹ _ hc,inv2,add_comm]

theorem self_adjoint (J : Matrix V V E) (hc : ∀ g, (ρ g)ᵀ * J * ρ g = J)
    (hs : R.Jᵀ * J * R.J = J) (b : α ≃ α)
    (h : ∀ g, ρ g * R.J = R.J * ρ (b g)) (e : ∀ g, χ (b g) = χ g⁻¹) :
    R.idempotentᵀ * J = J * R.idempotent := by
  have ht := congrArg (· * R.J) hs
  dsimp only at ht
  rw [Matrix.mul_assoc _ R.J,R.square,mul_one] at ht
  have he : (1 + R.J)ᵀ * J = J * (1 + R.J) := by
    rw [transpose_add,transpose_one,add_mul,one_mul,ht,mul_add,mul_one]
  let P := cut ρ χ + cut ρ χ⁻¹
  have hp : P * (1 + R.J) = (1 + R.J) * P := by
    rw [mul_add,mul_one,add_mul (1 : Matrix V V E),one_mul,R.sum_reversed b h e]
  change ((2:E)⁻¹ • ((1 + R.J) * P))ᵀ * J = J * ((2:E)⁻¹ • ((1 + R.J) * P))
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,transpose_mul,Matrix.mul_assoc,
    he,← Matrix.mul_assoc,sum_adjoint J hc,Matrix.mul_assoc,hp]

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end


-- Positive.DiagonalPartOfRealImage
section



/-! # Recovering a diagonal character basis from a basis of the real projector -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
namespace Reversal
variable (R : Reversal ρ χ)

variable [CharZero E] (F : Frame R.idempotent ι)

def diagonalPart : (ι → E) →ₗ[E] Diamond.weight (linear ρ) χ :=
  ((cut ρ χ).toLin'.codRestrict (Diamond.weight (linear ρ) χ) (cut_image ρ χ)).comp F.U.toLin'

theorem recover (x : ι → E) :
    (R.diagonalPart F x).val + R.J *ᵥ (R.diagonalPart F x).val = F.U *ᵥ x := by
  obtain ⟨y,hy,he⟩ := R.image (F.U *ᵥ x)
  rw [mulVec_mulVec,Parts.fix_left] at he
  change cut ρ χ *ᵥ (F.U *ᵥ x) + R.J *ᵥ (cut ρ χ *ᵥ (F.U *ᵥ x)) = _
  rw [he,R.first hy]

theorem diagonal_bijective : Function.Bijective (R.diagonalPart F) := by
  constructor
  · intro x y he
    have h : F.U *ᵥ x = F.U *ᵥ y := by rw [← R.recover F x,← R.recover F y,he]
    have hh := congrArg (F.L *ᵥ ·) h
    dsimp only at hh
    rwa [mulVec_mulVec,mulVec_mulVec,F.lu,one_mulVec,one_mulVec] at hh
  · intro y
    refine ⟨F.L *ᵥ (y.val + R.J *ᵥ y.val),Subtype.ext ?_⟩
    change cut ρ χ *ᵥ (F.U *ᵥ (F.L *ᵥ (y.val + R.J *ᵥ y.val))) = y.val
    rw [mulVec_mulVec _ F.U F.L,F.ul,R.fixed_point (x:=y.val + R.J *ᵥ y.val)
      ⟨_,y.property,rfl⟩,R.first y.property]

def diagonalBasis := LinearEquiv.ofBijective (R.diagonalPart F) (R.diagonal_bijective F)

theorem diagonal_inclusion : R.inclusion (R.diagonalBasis F) = F.U := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [R.inclusion_val]
  exact R.recover F _

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end


-- Positive.DiagonalTransportFromSymmetries
section


/-! # Transport of a character basis from the action on all diagonal symmetries -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Middle
open Matrix Module Control.Adeles.Pieces Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {E V ι α : Type u} [Field E] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup α] [Fintype α]
    {ρ : α →* Matrix V V E} {χ : α →* Eˣ}
namespace Reversal
variable (R : Reversal ρ χ)

variable [CharZero E] (F : Frame R.idempotent ι)
    (G : Matrix V V E) (T : Matrix ι ι E)

theorem stable_diagonal (hc : G * R.J = R.J * G)
    (ht : G * F.U = F.U * T) (he : ∀ h, ρ h * G = G * ρ h) :
    G * column (R.diagonalBasis F) = column (R.diagonalBasis F) * T := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : ι → E := Pi.single i (1 : E)
  let y := (R.diagonalBasis F x).val
  have hy : G *ᵥ y ∈ Diamond.weight (linear ρ) χ := by
    intro h
    change ρ h *ᵥ (G *ᵥ y) = (χ h).val • (G *ᵥ y)
    have hu : ρ h *ᵥ y = (χ h).val • y := (R.diagonalBasis F x).property h
    rw [mulVec_mulVec,he,← mulVec_mulVec,hu,mulVec_smul]
  rw [← mulVec_mulVec,← mulVec_mulVec,column_val,column_val]
  change G *ᵥ y = cut ρ χ *ᵥ (F.U *ᵥ (T *ᵥ x))
  have hh : F.U *ᵥ x = y + R.J *ᵥ y := (R.recover F x).symm
  rw [mulVec_mulVec _ F.U T,← ht,← mulVec_mulVec,hh,mulVec_add,
    mulVec_mulVec _ G R.J,hc,← mulVec_mulVec,R.first hy]

theorem diagonal_transport (hc : G * R.J = R.J * G)
    (ht : G * F.U = F.U * T)
    (he : (∀ h, ρ h * G = G * ρ h) ∨ (∀ h, ρ h * G = G * ρ h⁻¹)) :
    G * column (R.diagonalBasis F) = column (R.diagonalBasis F) * T ∨
    G * column (R.diagonalBasis F) = R.J * (column (R.diagonalBasis F) * T) := by
  rcases he with he|he
  · exact Or.inl (R.stable_diagonal F G T hc ht he)
  right
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : ι → E := Pi.single i (1 : E)
  let y := (R.diagonalBasis F x).val
  have hy : G *ᵥ y ∈ Diamond.weight (linear ρ) χ⁻¹ := by
    intro h
    change ρ h *ᵥ (G *ᵥ y) = (χ⁻¹ h).val • (G *ᵥ y)
    have hu : ρ h⁻¹ *ᵥ y = (χ h⁻¹).val • y := (R.diagonalBasis F x).property h⁻¹
    rw [mulVec_mulVec,he,← mulVec_mulVec,hu,mulVec_smul,map_inv,MonoidHom.inv_apply]
  have hy' := R.forward_mem hy
  rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,column_val,column_val]
  change G *ᵥ y = R.J *ᵥ (cut ρ χ *ᵥ (F.U *ᵥ (T *ᵥ x)))
  have hh : F.U *ᵥ x = y + R.J *ᵥ y := (R.recover F x).symm
  have hf := R.first hy'
  rw [mulVec_mulVec _ R.J R.J,R.square,one_mulVec,add_comm] at hf
  rw [mulVec_mulVec _ F.U T,← ht,← mulVec_mulVec,hh,mulVec_add,
    mulVec_mulVec _ G R.J,hc,← mulVec_mulVec,hf,mulVec_mulVec _ R.J R.J,R.square,one_mulVec]

end Reversal
end BUFM.PositiveBG.SinglePlace.Middle

end
end


-- Positive.SelectingDeepAxes
section


/-! # Choosing the ordinary depth after the finite characters are fixed -/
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

theorem select (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t) (start : X.t → ℕ)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b₀) :
    ∃ t : X.t → ℕ, (∀ v, 0 < t v) ∧ (∀ v, start v ≤ t v) ∧
      ∃ h : DeepAxes D₁ a r t, h.Range C v₀ := by
  obtain ⟨d,hd,hm⟩ := hb
  obtain ⟨l,hl⟩ := UnitScalars.sufficiently_deep D₁ a r
  let b := max (required D₁ a r C v₀ hp) (2 + Fintype.card ι)
  let t (v : X.t) := max (max (start v) l) (ram (L.primes v).val * b) + 1
  refine ⟨t,fun _ ↦ Nat.succ_pos _,fun v ↦ ?_,hl t (fun v ↦ ?_),hp,?_,b,
    le_max_left _ _,le_max_right _ _,fun v ↦ ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_succ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_succ _))
  · exact (bound_at_two _ (hp v₀) ι (hd v₀)).trans hm
  exact (le_max_right _ _).trans (Nat.le_succ _)

omit [DecidableEq X.WeightIndex] [DecidableEq X.s] in
theorem units (X : FullSpace L p b₀ ι O) (A : LocalClassFieldTheory.{u}) :
    Nonempty (LocalUnits X) :=
  ⟨fun v ↦ (A K _ _ (L.above v)).some⟩

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ShiftedFiltrationRank
section


/-! # Every step of the Tate-shifted filtration has the expected rank -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

open Bundle Hecke PositiveBG.AtCoefficient
variable {ω η : E} {u₀ : (ZMod m)ˣ} {c : O}
set_option maxHeartbeats 3800000

theorem Variation.shifted [CharZero E] [Nonempty ι] [DecidableEq ι]
    (X : Variation s f ω η) (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m)
    (hc : c * (Fintype.card (symmetry s O) : O) = 1)
    (hw : IsPrimitiveRoot ω m) (hl : IsPrimitiveRoot η m) (he : ω = η ^ u₀.val.val)
    (d : ι ≃ Fin (Fintype.card ι)) (k : ℤ)
    (hd : ∀ i, katzWeight u₀ s i + k = (d i).val) (j : ℕ) :
    X.dimensionAt (j - k) = Fintype.card ι - j := by
  rw [X.origin_count hs hf hx hc,← Nat.card_Ico]
  have hh (i : ι) : (j:ℤ) - k ≤ X.origin (hs.row i) ↔ j ≤ (d i).val := by
    rw [first_degree_eq hs i hw hl he (X.degree _),sub_le_iff_le_add,hd,Int.ofNat_le]
  refine card_bij (fun i _ ↦ (d i).val) ?_ ?_ ?_
  · intro i h
    exact mem_Ico.mpr ⟨(hh i).mp (mem_filter.mp h).2,(d i).isLt⟩
  · exact fun i _ t _ ht ↦ d.injective (Fin.ext ht)
  intro t ht
  obtain ⟨i,hi⟩ := d.surjective ⟨t,(mem_Ico.mp ht).2⟩
  have hv : (d i).val = t := congrArg Fin.val hi
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(hh i).mpr (hv.symm ▸ (mem_Ico.mp ht).1)⟩,hv⟩

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatIsocrystal
section



/-! # Explicit diagonal Frobenius basis on the special fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

open Bundle Hecke PositiveBG.AtCoefficient
variable {ω η : E} {u₀ : (ZMod m)ˣ} {c : O}
set_option maxHeartbeats 3800000

/-- Frobenius and the full diagonal decomposition of the Fermat
isocrystal after evaluating one coefficient factor. -/
structure FermatPhi (s : ι → ZMod m) (E : Type u) [Field E] where
  V : Type u
  [fin : Fintype V]
  [dec : DecidableEq V]
  a : symmetry s E →* Matrix V V E
  Φ : Matrix V V E
  X : Eigenframe a (RingHom.id E)
    (fun t : Characters (Slots s) m ↦ coordinate s E t.val)
  α : Characters (Slots s) m → E
  nonzero : ∀ t, α t ≠ 0
  eig : Φ * X.U = X.U * diagonal α

attribute [instance] FermatPhi.fin FermatPhi.dec

namespace FermatPhi
variable (T : FermatPhi s E) [CharZero E] [DecidableEq ι]

def denominator (s : ι → ZMod m) (E : Type u) [Field E] :=
  (Fintype.card (symmetry s E) : E)⁻¹

theorem denominator_spec (s : ι → ZMod m) (E : Type u) [Field E] [CharZero E] :
    denominator s E * (Fintype.card (symmetry s E) : E) = 1 := by
  unfold denominator
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ↥(symmetry s E))))

def projector := part T.a (select s E) (denominator s E)

theorem frame_ordered [Nonempty ι] (hs : Admissible s) {x : Eˣ}
    (hx : IsPrimitiveRoot x m) :
    ∃ F : Frame T.projector ι,
      T.Φ * F.U = F.U * diagonal (fun i ↦ T.α (hs.row i)) := by
  let j := hs.row
  have hj := hs.row_injective
  have he := extends_iff hs (RingHom.id E).injective hx
  refine ⟨⟨T.X.U.submatrix id j,T.X.L.submatrix j id,
    T.X.selected (select s E) (denominator_spec s E) j hj he,
    restrict_inverse j hj T.X.lu⟩,?_⟩
  change T.Φ * T.X.U.submatrix id j = _
  rw [restrict_columns,T.eig,restrict_diagonal]
  rfl

end FermatPhi

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FullFermatFrobenius
section




/-! # The full diagonal action and the linear Frobenius at the Fermat fibre -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching Bundle
open scoped Classical
variable {E ι : Type u} [Field E] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 3600000

/-- Geometric data before taking any character summand. -/
structure FullFrobenius (s : ι → ZMod m) (E : Type u) [Field E] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  a : (Slots s → rootsOfUnity m E) →* Matrix W W E
  X : Decomposition s (RingHom.id E) a
  Φ : GL W E
  comm : ∀ z, Φ.val * a z = a z * Φ.val

attribute [instance] FullFrobenius.fin FullFrobenius.dec

namespace FullFrobenius
variable (F : FullFrobenius s E)

def scalars (t : Characters (Slots s) m) := (F.X.L * F.Φ.val * F.X.U) t t

def spectrum (z : Slots s → rootsOfUnity m E) :=
  diagonal fun t : Characters (Slots s) m ↦ tupleChar (eigenvalue (RingHom.id E)) t.val z

theorem right (z : Slots s → rootsOfUnity m E) :
    F.a z * F.X.U = F.X.U * spectrum z :=
  F.X.eigen z

theorem left (z : Slots s → rootsOfUnity m E) :
    F.X.L * F.a z = spectrum z * F.X.L := by
  have e := congrArg (fun a ↦ F.X.L * a * F.X.L) (F.right z)
  simp only [← Matrix.mul_assoc,F.X.lu,Matrix.one_mul] at e
  rw [Matrix.mul_assoc _ F.X.U,F.X.ul,Matrix.mul_one] at e
  exact e

theorem commutes (z : Slots s → rootsOfUnity m E) :
    spectrum z * (F.X.L * F.Φ.val * F.X.U) =
      F.X.L * F.Φ.val * F.X.U * spectrum z := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← F.left,Matrix.mul_assoc F.X.L,← F.comm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (F.a z),F.right,← Matrix.mul_assoc]

end FullFrobenius

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.LinearFermatEigenvalues
section


/-! # Simple diagonal characters force Frobenius to preserve their lines -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching Bundle
open scoped Classical
variable {E ι : Type u} [Field E] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 3600000
namespace FullFrobenius
variable (F : FullFrobenius s E) {ξ : Eˣ} (hx : IsPrimitiveRoot ξ m)

include hx in
theorem diagonal_form :
    F.X.L * F.Φ.val * F.X.U = diagonal F.scalars := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq];rfl
  rw [diagonal_apply_ne _ he]
  by_contra hn
  apply he
  refine Characters.ext (tuple_injective
    (injective_of_differences (separates (RingHom.id E).injective hx)) (fun z ↦ ?_))
  have hr := congrArg (fun T ↦ T i j) (F.commutes z)
  simp only [spectrum,diagonal_mul,mul_diagonal] at hr
  exact mul_right_cancel₀ hn (hr.trans (mul_comm _ _))

include hx in
theorem eigen : F.Φ.val * F.X.U = F.X.U * diagonal F.scalars := by
  rw [← F.diagonal_form hx,← Matrix.mul_assoc,← Matrix.mul_assoc,F.X.ul,Matrix.one_mul]

include hx in
theorem nonzero (t : Characters (Slots s) m) : F.scalars t ≠ 0 := by
  have he : F.X.L * (F.Φ⁻¹).val * F.X.U * diagonal F.scalars = 1 := by
    rw [Matrix.mul_assoc _ F.X.U,← F.eigen hx,← Matrix.mul_assoc,Matrix.mul_assoc F.X.L,
      Units.inv_mul,Matrix.mul_one,F.X.lu]
  have hv := congrArg (fun M ↦ M t t) he
  simp only [mul_diagonal,one_apply_eq] at hv
  exact right_ne_zero_of_mul (hv.trans_ne one_ne_zero)

def restricted : Eigenframe (F.a.comp (symmetry s E).subtype) (RingHom.id E)
    (fun t : Characters (Slots s) m ↦ coordinate s E t.val) where
  U := F.X.U
  L := F.X.L
  ul := F.X.ul
  lu := F.X.lu
  eigen z := by
    change F.a z.val * F.X.U = _
    rw [F.right]
    simp only [spectrum,eval]

def isocrystal (hx : IsPrimitiveRoot ξ m) : FermatPhi s E where
  V := F.W
  a := F.a.comp (symmetry s E).subtype
  Φ := F.Φ.val
  X := F.restricted
  α := F.scalars
  nonzero := F.nonzero hx
  eig := F.eigen hx

end FullFrobenius

end BUFM.Dwork.DualPair.Integral.Diagonal

end
end


-- Positive.TwoLocalKernels
section




/-! # The kernel of the retained action cuts out both local subgroups -/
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

open Common

omit [NumberField K] [DecidableEq X.WeightIndex] [DecidableEq X.s] in
theorem insideOld {g : Panel.iw W ι} (C : Panel.Characters hj.params W) :
    (C.levels ι).oldMap g = 1 ↔ g.val ∈ kernelGroup (C.levels ι).oldMap := by
  refine ⟨fun hx ↦ kernel_mem g hx,?_⟩
  rintro ⟨y,hy,he⟩
  have : y = g := Subtype.ext he
  exact this ▸ (show (C.levels ι).oldMap y = 1 from hy)

omit [DecidableEq X.s]
theorem both (C : Panel.Characters hj.params W) (g : U) :
    h.totalAction ht c o hc ho C g = 1 ↔
      c g.val ∈ allFactors (h.level ht).K ∧ o g.val ∈ kernelGroup (C.levels ι).oldMap := by
  rw [totalAction,MonoidHom.prod_apply,Prod.ext_iff,MonoidHom.comp_apply,
    MonoidHom.inv_apply,MonoidHom.comp_apply]
  change h.weight ht (pullP ht c hc g) = 1 ∧
    ((C.levels ι).oldMap (pullOld o ho g))⁻¹ = 1 ↔ _
  rw [inv_eq_one,h.kernel ht,insideOld C]
  rfl

theorem insideP : allFactors (h.level ht).K ≤ allFactors (lower X ht).K := by
  intro g hg v hv
  exact OrdinaryGroup.retained_le (hg v hv)

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.FactoringTheAction
section




/-! # Factoring the diagonal cover at the primary and the old levels -/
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

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

abbrev raisedAt (c₀ : T₀.Part (primary X).GroupAt) (U₀ : Subgroup T₀.H) :=
  c₀.refineAt U₀ (allFactors (lower X ht).K)

def action (C : Panel.Characters hj.params W) : raisedAt ht c₀ U₀ →* actionGroup X a j :=
  h.totalAction ht c₀.proj o.proj (fun _ hx ↦ hx.2) B.old_values C


omit [DecidableEq X.s] in
theorem action_kernel (C : Panel.Characters hj.params W) :
    kernelGroup (h.action ht B C) =
      o.refineAt (c₀.refineAt U₀ (allFactors (h.level ht).K))
        (kernelGroup (C.levels ι).oldMap) := by
  have hh (g : raisedAt ht c₀ U₀) : h.action ht B C g = 1 ↔
      c₀.proj g.val ∈ allFactors (h.level ht).K ∧
        o.proj g.val ∈ kernelGroup (C.levels ι).oldMap :=
    h.both (U:=raisedAt ht c₀ U₀) ht c₀.proj o.proj (fun _ hx ↦ hx.2) B.old_values C g
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨h₁,h₂⟩ := (hh g).mp hg
    exact ⟨⟨g.prop.1,h₁⟩,h₂⟩
  rintro ⟨⟨hu,h₁⟩,h₂⟩
  let g : raisedAt ht c₀ U₀ := ⟨x,hu,h.insideP ht h₁⟩
  exact kernel_mem g ((hh g).mpr ⟨h₁,h₂⟩)

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LiftsAwayFromAuxiliaries
section


/-! # Representatives of the diagonal action with the required support -/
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

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

theorem supported_lifts (C : Panel.Characters hj.params W)
    (hd : Grid.Deeper w₀ (lower X ht)) :
    SupportedUnits q c₀ (h.action ht B C) R₀ := by
  rintro ⟨d,z⟩
  obtain ⟨x,hx,hxu⟩ := h.diagonal_lifts ht d
  obtain ⟨y,hy⟩ := C.onto_old ι z⁻¹
  obtain ⟨u,hu,hv,hq,hr⟩ := B.lift hd.inclusion x y
  refine ⟨u,?_,hq,by rw [hu];exact hxu,hr⟩
  let hc : ∀ g ∈ raisedAt ht c₀ U₀, c₀.proj g ∈ allFactors (lower X ht).K :=
    fun _ h ↦ h.2
  have he : pullP ht c₀.proj hc u = x := Subtype.ext hu
  have hf : pullOld o.proj (B.old_values (H:=allFactors (lower X ht).K)) u = y := Subtype.ext hv
  change (h.weight ht (pullP ht c₀.proj hc u),
    ((C.levels ι).oldMap (pullOld o.proj (B.old_values (H:=allFactors (lower X ht).K)) u))⁻¹)
      = (d,z)
  rw [he,hf,hx,hy,inv_inv]

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SharedRetainedLevel
section


/-! # The product level after passing to the kernel of the character -/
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

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

variable {v₀ : X.t}

theorem diagonal_test (hr : h.Range C v₀)
    (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1) :
    T₀.DiagonalCoordinates p b₀ ι (h.action ht B C) :=
  hr.test (U:=raisedAt ht c₀ U₀) h ht c₀.proj o.proj (fun _ hx ↦ hx.2) B.old_values hf

omit [DecidableEq X.s]
theorem resulting_level (C : Panel.Characters hj.params W) (hd : Grid.Deeper w₀ (lower X ht))
    (htop : c₀.OpenAt (allFactors (h.level ht).K))
    (haway : o.OpenAt (kernelGroup (C.levels ι).oldMap)) :
    SharedSubgroup q c₀ (h.level ht) R₀ (kernelGroup (h.action ht B C)) := by
  rw [h.action_kernel ht B]
  exact B.ordinary_after ((h.insideP ht).trans hd.inclusion) htop haway

theorem extends_auxiliary (C : Panel.Characters hj.params W) :
    ∃ V, Box q (kernelGroup (h.action ht B C)) K₀ V := by
  rw [h.action_kernel ht B]
  exact B.auxiliary_after _ _

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end
