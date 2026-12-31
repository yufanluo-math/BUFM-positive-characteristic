import CoreBatch00315
import CoreBatch00268
import CoreBatch00248
import CoreBatch00253
import CoreBatch00295
import CoreBatch00282


-- Positive.GridCharacter
section


/-! # The diamond quotient for inverse right translation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace OrdinaryGroup
open Control Control.Adeles Finset
variable {ι F R : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CommRing R]
    {A B : Matrix ι ι R} {T : ι → Subgroup Rˣ}

variable {V : Type u} {L : V → Panel.Place.{u}} {n : ℕ} (B₀ : ∀ v, Panel.Frame (L v) ι n)
    {t : V → ℕ} {D : Type u} [CommGroup D]
open UpperPoints

variable (ht : ∀ v, 0 < t v) (d : ∀ v, ι → FiniteAxis (L v) (t v) D)

abbrev DiagonalUnits (L : V → Panel.Place.{u}) (ι : Type u) := ∀ v, ι → (L v).Oˣ

def representative (u : DiagonalUnits L ι) : allFactors (coarse B₀ ht).K :=
  ⟨fun v ↦ (L v).torus (u v),fun v _ ↦ torus_mem _ (ht v)⟩

theorem supported (u : DiagonalUnits L ι) :
    (grid B₀).UnitsAt (representative B₀ ht u).val⁻¹ :=
  fun v ↦ inverse_form (u v)

theorem slot (u : DiagonalUnits L ι) (v : V) (i : ι) :
    unit (ht v) (component B₀ ht v (representative B₀ ht u)) i = u v i :=
  read_torus (u v) (ht v) i

variable [Fintype V]

def onTorus (d : ∀ v, ι → FiniteAxis (L v) (t v) D) (u : DiagonalUnits L ι) :=
  ∏ v, ∏ i, (d v i).f (u v i)

/-- The point action uses the inverse of right translation. -/
def levelCharacter : allFactors (coarse B₀ ht).K →* D := (total B₀ ht d)⁻¹

theorem rep_inv (u : DiagonalUnits L ι) :
    levelCharacter B₀ ht d (representative B₀ ht u)⁻¹ = onTorus d u := by
  rw [map_inv,levelCharacter,MonoidHom.inv_apply,inv_inv,total_value]
  simp only [slot,onTorus]

theorem lifts (hs : Function.Surjective (onTorus d)) (δ : D) :
    ∃ x : allFactors (coarse B₀ ht).K,
      levelCharacter B₀ ht d x = δ ∧ (grid B₀).UnitsAt x.val⁻¹ := by
  obtain ⟨u,hu⟩ := hs (δ⁻¹)
  refine ⟨representative B₀ ht u,?_,supported B₀ ht u⟩
  rw [← _root_.inv_inj,← map_inv,rep_inv,hu]

theorem retained_product
    (hs : ∀ u, onTorus d u = 1 → ∀ v i, (d v i).f (u v i) = 1)
    (x : allFactors (coarse B₀ ht).K) :
    levelCharacter B₀ ht d x = 1 ↔ x.val ∈ allFactors (fine B₀ ht d).K := by
  rw [levelCharacter,MonoidHom.inv_apply,inv_eq_one,total_value]
  constructor
  · intro h v _
    exact (retained_iff (d:=d v) (ht v) (component B₀ ht v x)).mpr
      (hs (fun z i ↦ unit (ht z) (component B₀ ht z x) i) h v)
  intro h
  exact Finset.prod_eq_one fun v _ ↦ Finset.prod_eq_one fun i _ ↦
    (retained_iff (d:=d v) (ht v) (component B₀ ht v x)).mp (h _ (Set.mem_univ v)) i

end OrdinaryGroup
end BUFM.PositiveBG

end
end


-- Positive.OldDiagonalQuotient
section




/-! # Constituents of the old diagonal quotient -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L} {G : Type u} [CommGroup G]

namespace Characters

theorem onto_old [Fact p.Prime] (D : Characters P L) (ι : Type u)
    [Fintype ι] [LinearOrder ι] : Function.Surjective (D.levels ι).oldMap := by
  apply onto_from_generators
  intro a
  obtain ⟨g,hg⟩ := D.surjective ι (generator (p^(2*j)) a)
  exact ⟨g,(congrArg (reductionMap _ (oldIndex p j)) hg).trans (reduce_basis _ a)⟩

def entry (D : Characters P L) (k : J) (i : ι) :
    (L k).Kˣ →* GroupOf (J × ι) (p^j) :=
  (reductionMap _ (oldIndex p j)).comp
    ((MonoidHom.mulSingle (fun _ : J × ι ↦ Component p j) (k,i)).comp (D.δ k))

omit [Fintype J] [Fintype ι] [LinearOrder ι] [DecidableEq J] in
theorem powers (x : GroupOf (J × ι) (p^j)) : x^(p^j) = 1 := by
  funext a
  rw [Pi.pow_apply,← ofAdd_toAdd (x a),← ofAdd_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem entries (D : Characters P L) (g : iw L ι) :
    (∏ k, ∏ i, D.entry k i (diagonalUnit L k i g)) = (D.levels ι).oldMap g := by
  simp only [entry,MonoidHom.comp_apply,← map_prod]
  apply congrArg (reductionMap _ (oldIndex p j))
  let y := retained D.δ ι g
  suffices ∏ a : J × ι, Pi.mulSingle a (y a) = y by
    rw [Fintype.prod_prod_type] at this
    exact this
  funext a
  rw [Finset.prod_apply,Finset.prod_eq_single a]
  · exact Pi.mulSingle_eq_same _ _
  · exact fun b _ hb ↦ Pi.mulSingle_eq_of_ne (Ne.symm hb) _
  simp

end Characters

end BUFM.Control.Panel

end
end


-- Positive.EquivariantHodgeBundle
section


/-! # Constant multiplicities of integral character projectors in each degree -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

/-- Direct sum of the relative Hodge bundles on an affine integral base.
The degree projectors commute with every fibrewise symmetry. -/
structure HodgeAction (H V A : Type u) [CommGroup H] [Fintype V] [DecidableEq V] [CommRing A] where
  a : H →* Matrix V V A
  d : ℤ → Matrix V V A
  square : ∀ j, d j * d j = d j
  comm : ∀ j g, d j * a g = a g * d j

abbrev lift (i : O →+* A) (χ : H →* Oˣ) : H →* Aˣ :=
  (Units.map i.toMonoidHom).comp χ

namespace HodgeAction
variable (B : HodgeAction H V A)

def piece (i : O →+* A) (χ : H →* Oˣ) (c : O) (j : ℤ) : Matrix V V A :=
  part B.a (lift i χ) (i c) * B.d j

omit [IsDomain A] in
theorem idempotent (i : O →+* A) (χ : H →* Oˣ) (hc : c * (Fintype.card H : O) = 1)
    (j : ℤ) : B.piece i χ c j * B.piece i χ c j = B.piece i χ c j := by
  have h : i c * (Fintype.card H : A) = 1 := by rw [← map_natCast i,← map_mul,hc,map_one]
  have he : B.d j * part B.a (lift i χ) (i c) = part B.a (lift i χ) (i c) * B.d j := by
    simp only [part,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,B.comm]
  rw [piece,Matrix.mul_assoc,← Matrix.mul_assoc (B.d j),he,Matrix.mul_assoc,B.square,
    ← Matrix.mul_assoc,idem _ _ h]

theorem constant_piece (i : O →+* A) (χ : H →* Oˣ) (hc : c * (Fintype.card H : O) = 1)
    (j : ℤ) (g h : A →+* E) :
    (g.mapMatrix (B.piece i χ c j)).trace = (h.mapMatrix (B.piece i χ c j)).trace :=
  constant_rank g h _ (B.idempotent i χ hc j)

end HodgeAction

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.ProjectorOnEigenframe
section


/-! # Projector on simultaneous eigenvectors after base change -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

/-- A diagonal basis over a field containing the values of all the characters. -/
structure Eigenframe (a : H → Matrix V V E) (f : O →+* E) (b : I → (H →* Oˣ)) where
  U : Matrix V I E
  L : Matrix I V E
  ul : U * L = 1
  lu : L * U = 1
  eigen : ∀ g, a g * U = U * diagonal fun t ↦ f (b t g).val

namespace Eigenframe
variable {b : I → (H →* Oˣ)} {r : H → Matrix V V E} (X : Eigenframe r f b)

omit [Fintype H] in
theorem value (g : H) (v : V) (i : I) : (r g * X.U) v i = X.U v i * f (b i g).val := by
  rw [X.eigen,Matrix.mul_diagonal]

variable [IsDomain O]

theorem projector (χ : H →* Oˣ) (hc : c * (Fintype.card H : O) = 1) :
    (f c • ∑ g, f (χ g⁻¹).val • r g) * X.U =
      X.U * diagonal (fun i ↦ if b i = χ then (1:E) else 0) := by
  ext v i
  rw [Matrix.mul_diagonal,Matrix.smul_mul,Matrix.sum_mul,Matrix.smul_apply,Matrix.sum_apply]
  simp only [Matrix.smul_mul,Matrix.smul_apply,X.value,smul_eq_mul]
  have he : ∀ g, f (χ g⁻¹).val * (X.U v i * f (b i g).val) =
      X.U v i * f ((χ g⁻¹).val * (b i g).val) := by
    intro g
    rw [map_mul,mul_left_comm]
  simp_rw [he]
  rw [← mul_sum,← map_sum,sum_values,mul_left_comm (f c),← map_mul]
  split
  · rw [hc,map_one]
  · rw [mul_zero,map_zero]

end Eigenframe

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.GradedTraceMultiplicity
section


/-! # Reading a labelled multiplicity in an equivariant Hodge decomposition -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

structure Split (B : HodgeAction H V A) (g : A →+* E) (f : O →+* E)
    (b : I → (H →* Oˣ)) (w : I → ℤ)
    extends Eigenframe (fun z ↦ g.mapMatrix (B.a z)) f b where
  degrees : ∀ d, g.mapMatrix (B.d d) * U = U * diagonal fun i ↦ if w i = d then (1:E) else 0

def occurs (b : I → (H →* Oˣ)) (w : I → ℤ) (χ : H →* Oˣ) (d : ℤ) :=
  univ.filter fun i ↦ b i = χ ∧ w i = d

namespace Split
variable {i : O →+* A} {g : A →+* E} {B : HodgeAction H V A}
    {b : I → (H →* Oˣ)} {w : I → ℤ} (X : Split B g f b w) [IsDomain O]

include X
omit [IsDomain A] in
theorem trace_piece (hi : g.comp i = f) (χ : H →* Oˣ)
    (hc : c * (Fintype.card H : O) = 1) (d : ℤ) :
    (g.mapMatrix (B.piece i χ c d)).trace = (occurs b w χ d).card := by
  have he : g.mapMatrix (part B.a (lift i χ) (i c)) * X.U =
      X.U * diagonal fun t ↦ if b t = χ then (1:E) else 0 := by
    rw [← X.toEigenframe.projector χ hc]
    congr 1
    simp only [part,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ext l k
    simp only [RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,smul_eq_mul,
      map_mul,← hi,RingHom.comp_apply]
    rfl
  rw [HodgeAction.piece,map_mul]
  conv_lhs =>
    enter [1]
    rw [← Matrix.mul_one (_ * _),← X.ul]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc _ _ X.U,X.degrees,
    ← Matrix.mul_assoc _ X.U,he,← Matrix.mul_assoc,← Matrix.mul_assoc,X.lu,
    Matrix.one_mul,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,occurs,← sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b j = χ <;> simp [h]

end Split

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.MatchingHodgeBases
section


/-! # Simultaneous matching of all degrees and characters at two points -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

variable [IsDomain O] [CharZero E] {B : HodgeAction H V A} {i : O →+* A}
    {g h : A →+* E} {b : I → (H →* Oˣ)} {w : I → ℤ}
    {b' : J → (H →* Oˣ)} {w' : J → ℤ}

theorem match_degrees (X : Split B g f b w) (Y : Split B h f b' w')
    (hg : g.comp i = f) (hh : h.comp i = f) (hc : c * (Fintype.card H : O) = 1) :
    ∃ e : I ≃ J, ∀ t, b' (e t) = b t ∧ w' (e t) = w t := by
  let u (t : I) := (b t,w t)
  let v (t : J) := (b' t,w' t)
  have ha (z) : Fintype.card {t // u t = z} = Fintype.card {t // v t = z} := by
    obtain ⟨χ,d⟩ := z
    have ht := B.constant_piece i χ hc d g h
    rw [X.trace_piece hg χ hc,Y.trace_piece hh χ hc] at ht
    have he := Nat.cast_injective (R:=E) ht
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [u,v,Prod.mk.injEq,occurs] using he
  let a z := Fintype.equivOfCardEq (ha z)
  exact ⟨Equiv.ofFiberEquiv a,fun t ↦ Prod.mk.inj (Equiv.ofFiberEquiv_map a t)⟩

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.RestrictHodgeColumns
section


/-! # A square comparison matrix from independent columns in a direct summand -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

variable {Y : Matrix V I E} {Z : Matrix I V E}

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] in
theorem restrict_columns (M : Matrix V V E) (Y : Matrix V I E) (j : ι → I) :
    M * Y.submatrix id j = (M * Y).submatrix id j := by
  rw [Matrix.submatrix_mul M Y id id j Function.bijective_id]
  rfl

omit [DecidableEq V] [Fintype V] in
theorem restrict_diagonal (Y : Matrix V I E) (d : I → E) (j : ι → I) :
    (Y * diagonal d).submatrix id j = Y.submatrix id j * diagonal (d ∘ j) := by
  ext v k
  rw [submatrix_apply,Matrix.mul_diagonal,Matrix.mul_diagonal]
  rfl

omit [DecidableEq V] [Fintype ι] [Fintype I] in
theorem restrict_inverse (j : ι → I) (hj : Function.Injective j) (h : Z * Y = 1) :
    Z.submatrix j id * Y.submatrix id j = 1 := by
  rw [← Matrix.submatrix_mul Z Y j id j Function.bijective_id,h]
  ext a b
  simp only [submatrix_apply,one_apply,hj.eq_iff]

omit [DecidableEq V] [Fintype I] in
theorem change_frame (P : Matrix V ι E) (Q : Matrix ι V E) (j : ι → I)
    (hj : Function.Injective j) (h : Z * Y = 1)
    (he : P * Q * Y.submatrix id j = Y.submatrix id j) :
    ∃ R : GL ι E, P * R.val = Y.submatrix id j := by
  have hl : (Z.submatrix j id * P) * (Q * Y.submatrix id j) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P,he,restrict_inverse j hj h]
  exact ⟨⟨_,_,Matrix.mul_eq_one_comm.mp hl,hl⟩,by
    change P * (Q * Y.submatrix id j) = _
    rw [← Matrix.mul_assoc,he]⟩

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.FrobeniusEigenframe
section


/-! # An explicit basis of the chosen projector in a simultaneous eigenframe -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

variable {b : I → (H →* Eˣ)} {r : H →* Matrix V V E} {z : E}

omit [DecidableEq ι] in
theorem Eigenframe.selected (X : Eigenframe r (RingHom.id E) b) (χ : H →* Eˣ)
    (hz : z * (Fintype.card H : E) = 1) (j : ι → I)
    (hj : Function.Injective j) (he : ∀ i, b i = χ ↔ i ∈ Set.range j) :
    X.U.submatrix id j * X.L.submatrix j id = part r χ z := by
  have hs : part r χ z * X.U = X.U * diagonal (fun i ↦ if b i = χ then (1:E) else 0) :=
    X.projector _ hz
  conv_rhs =>
    rw [← Matrix.mul_one (part _ _ _),← X.ul,← Matrix.mul_assoc,hs]
  ext v w
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Fintype.sum_of_injective j hj
  · intro t ht
    rw [Matrix.mul_diagonal,if_neg (mt (he t).mp ht),mul_zero,zero_mul]
  intro i
  rw [Matrix.mul_diagonal,if_pos ((he _).mpr ⟨i,rfl⟩),mul_one]
  rfl

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.HodgeBasisOnSummand
section



/-! # From an equivariant Hodge decomposition to a basis on an integral summand -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

variable [IsDomain O] {b : I → (H →* Oˣ)}

theorem projected_basis (F : Frame (part a χ c) ι) (hc : c * (Fintype.card H : O) = 1)
    (X : Eigenframe (fun g ↦ f.mapMatrix (a g)) f b)
    (j : ι → I) (hj : Function.Injective j) (he : ∀ t, b (j t) = χ) :
    ∃ R : GL ι E, F.U.map f * R.val = X.U.submatrix id j := by
  refine change_frame _ (F.L.map f) _ hj X.lu ?_
  rw [← Matrix.map_mul,F.ul,restrict_columns]
  have hp : (part a χ c).map f = f c • ∑ g, f (χ g⁻¹).val • f.mapMatrix (a g) := by
    change f.mapMatrix (part a χ c) = _
    simp only [part,Finset.smul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro g _
    ext i l
    simp only [RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  rw [hp,X.projector χ hc]
  ext v t
  simp only [submatrix_apply,Matrix.mul_diagonal,he,if_true,mul_one]

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.SemilinearHodgeSummand
section


/-! # Descent of a semilinear diagonalization to the labelled summand -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

omit [DecidableEq V] in
theorem descend_action (P : Matrix V ι E) (Q : Matrix ι V E) (Y : Matrix V I E)
    (j : ι → I) (R : GL ι E) (e : P * R.val = Y.submatrix id j) (hl : Q * P = 1)
    (T : Matrix V V E) (S : Matrix ι ι E) (h : T * P = P * S)
    (α : E →+* E) (hp : P.map α = P)
    (d : I → E)
    (ht : T * Y.map α = Y * diagonal d) :
    S * α.mapMatrix R.val = R.val * diagonal (d ∘ j) := by
  have ht' : T * (Y.submatrix id j).map α = (Y.submatrix id j) * diagonal (d ∘ j) := by
    change T * (Y.map α).submatrix id j = _
    rw [restrict_columns,ht,restrict_diagonal]
  rw [← e,Matrix.map_mul,hp,← Matrix.mul_assoc,h,Matrix.mul_assoc P S,Matrix.mul_assoc P R.val] at ht'
  have he := congrArg (fun Z ↦ Q * Z) ht'
  simpa only [← Matrix.mul_assoc,hl,Matrix.one_mul,RingHom.mapMatrix_apply] using he

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.SuccessiveQuotientsOfTheMovingDeRhamFiltration
section


/-! # The graded pieces of a filtered representation at one embedding -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

abbrev nextPart (F : ℤ → Submodule E (W → E)) (j : ℤ) :=
  (F (j+1)).comap (F j).subtype

/-- A comparison on the successive quotients, with no choice of a splitting. -/
structure Comparison (a : H →* Matrix W W E) (B : HodgeAction H V A) (g : A →+* E) where
  fil : ℤ → Submodule E (W → E)
  decreasing : Antitone fil
  stable : ∀ j h x, x ∈ fil j → a h *ᵥ x ∈ fil j
  graded : ∀ j, (fil j ⧸ nextPart fil j) ≃ₗ[E] LinearMap.range (g.mapMatrix (B.d j)).mulVecLin
  natural : ∀ j h x (hx : x ∈ fil j),
    (graded j ((nextPart fil j).mkQ ⟨a h *ᵥ x,stable j h x hx⟩)).val =
      g.mapMatrix (B.a h) *ᵥ (graded j ((nextPart fil j).mkQ ⟨x,hx⟩)).val

namespace Comparison
variable (T : Comparison a B g)

def symbol (j : ℤ) : T.fil j →ₗ[E] (V → E) :=
  (LinearMap.range (g.mapMatrix (B.d j)).mulVecLin).subtype.comp
    ((T.graded j).toLinearMap.comp (nextPart T.fil j).mkQ)

def extend (j : ℤ) : (W → E) →ₗ[E] (V → E) :=
  (T.symbol j).exists_extend.choose

theorem restrict (j : ℤ) (x : W → E) (hx : x ∈ T.fil j) :
    T.extend j x = (T.graded j ((nextPart T.fil j).mkQ ⟨x,hx⟩)).val :=
  LinearMap.congr_fun (T.symbol j).exists_extend.choose_spec ⟨x,hx⟩

theorem extend_zero (j : ℤ) (x : W → E) (hx : x ∈ T.fil (j+1)) : T.extend j x = 0 := by
  have hx' := T.decreasing (show j ≤ j+1 by omega) hx
  rw [T.restrict j x hx']
  have h : (nextPart T.fil j).mkQ ⟨x,hx'⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [h,map_zero]
  rfl

end Comparison

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.LiftingEveryGradedColumnToItsFiltrationStep
section


/-! # Choosing arbitrary representatives before imposing equivariance -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Comparison
variable (T : Comparison a B g) (X : Split B g (RingHom.id E) b w)

theorem lift (i : I) :
    ∃ x ∈ T.fil (w i), T.extend (w i) x = fun v ↦ X.U v i := by
  let y := fun v ↦ X.U v i
  have hy : y ∈ LinearMap.range (g.mapMatrix (B.d (w i))).mulVecLin := by
    refine ⟨y,?_⟩
    funext v
    change (g.mapMatrix (B.d (w i)) * X.U) v i = X.U v i
    rw [X.degrees,mul_diagonal,if_pos rfl,mul_one]
  obtain ⟨z,hz⟩ := (T.graded (w i)).surjective ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := (nextPart T.fil (w i)).mkQ_surjective z
  refine ⟨x.val,x.property,?_⟩
  rw [T.restrict _ _ x.property]
  exact congrArg Subtype.val hz

theorem transform (i : I) (x : W → E) (hx : x ∈ T.fil (w i))
    (he : T.extend (w i) x = fun v ↦ X.U v i) (h : H) :
    T.extend (w i) (a h *ᵥ x) = (b i h).val • fun v ↦ X.U v i := by
  rw [T.restrict _ _ (T.stable _ _ _ hx),T.natural,← T.restrict _ _ hx,he]
  funext v
  change (g.mapMatrix (B.a h) * X.U) v i = (b i h).val * X.U v i
  rw [X.eigen,mul_diagonal,mul_comm]
  rfl

end Comparison

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.EquivariantRepresentativesOfEachHodgeEigenvector
section


/-! # Averaging the lifts leaves their graded classes unchanged -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

variable [Fintype H] {c : E}
namespace Comparison
variable (T : Comparison a B g) (X : Split B g (RingHom.id E) b w)

theorem equivariant (hc : c * (Fintype.card H : E) = 1) (i : I) :
    ∃ x ∈ T.fil (w i), T.extend (w i) x = (fun v ↦ X.U v i) ∧
      ∀ h, a h *ᵥ x = (b i h).val • x := by
  obtain ⟨x,hx,he⟩ := T.lift X i
  have hsum (M : H → Matrix W W E) : (∑ z, M z) *ᵥ x = ∑ z, M z *ᵥ x := by
    funext j
    simp only [mulVec,dotProduct,Matrix.sum_apply,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨part a (b i) c *ᵥ x,?_,?_,?_⟩
  · rw [part,smul_mulVec_assoc,hsum]
    exact (T.fil _).smul_mem _ (Submodule.sum_mem _ fun h _ ↦ by
      rw [smul_mulVec_assoc]
      exact (T.fil _).smul_mem _ (T.stable _ _ _ hx))
  · rw [part,smul_mulVec_assoc,hsum,map_smul,map_sum]
    have h : ∀ z : H, T.extend (w i) (((b i z⁻¹).val • a z) *ᵥ x) = (fun v ↦ X.U v i) := by
      intro z
      rw [smul_mulVec_assoc,map_smul,T.transform X i x hx he,smul_smul,← Units.val_mul,
        ← map_mul,inv_mul_cancel,map_one,Units.val_one,one_smul]
    simp only [h,sum_const,card_univ,← Nat.cast_smul_eq_nsmul E,smul_smul,hc,one_smul]
  · intro h
    rw [mulVec_mulVec,left,smul_mulVec_assoc]

end Comparison

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.LeadingTermOfACombinationOfHodgeLifts
section


/-! # The first possible nonzero graded term of a linear combination -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

/-- Representatives of the graded columns. They have not yet been shown
to span the filtered space. -/
structure Columns (T : Comparison a B g) (X : Split B g (RingHom.id E) b w) where
  U : Matrix W I E
  mem : ∀ i, (fun x ↦ U x i) ∈ T.fil (w i)
  value : ∀ i, T.extend (w i) (fun x ↦ U x i) = fun v ↦ X.U v i
  eigen : ∀ h, a h * U = U * diagonal fun t ↦ (b t h).val

omit [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem combination (M : Matrix W I E) (v : I → E) :
    M *ᵥ v = ∑ i, v i • (fun x ↦ M x i) := by
  funext j
  simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

namespace Columns
variable {T : Comparison a B g} {X : Split B g (RingHom.id E) b w} (C : Columns T X)

theorem leading (v : I → E) (j : ℤ) (h : ∀ t, w t < j → v t = 0) :
    T.extend j (C.U *ᵥ v) = X.U *ᵥ (fun i ↦ if w i = j then v i else 0) := by
  rw [combination,combination,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rcases lt_trichotomy (w i) j with h₁|h₁|h₁
  · rw [if_neg h₁.ne,h i h₁,zero_smul,zero_smul]
  · subst j
    rw [if_pos rfl,C.value]
  · have he := T.decreasing (show j + 1 ≤ w i by omega) (C.mem i)
    rw [if_neg h₁.ne',T.extend_zero _ _ he,smul_zero,zero_smul]

end Columns

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.StrictnessForAllIntegralStepsOfTheMovingFiltration
section


/-! # The leading term detects the filtration degree and linear independence -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Columns
variable {T : Comparison a B g} {X : Split B g (RingHom.id E) b w} (C : Columns T X)

theorem strict (v : I → E) (j : ℤ) :
    C.U *ᵥ v ∈ T.fil j ↔ ∀ t, w t < j → v t = 0 := by
  constructor
  · intro hx t ht
    by_contra hv
    let S := univ.filter fun i ↦ v i ≠ 0
    have hS : t ∈ S := mem_filter.mpr ⟨mem_univ t,hv⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image S w ⟨t,hS⟩
    have hzero : ∀ l, w l < w i → v l = 0 := by
      intro l hl
      by_contra h
      exact not_le_of_gt hl (hmin l (mem_filter.mpr ⟨mem_univ l,h⟩))
    have hle : w i + 1 ≤ j := by have := hmin t hS; omega
    have h := T.extend_zero (w i) _ (T.decreasing hle hx)
    rw [C.leading v (w i) hzero] at h
    have e := congrArg X.L.mulVec h
    rw [mulVec_mulVec,X.lu,one_mulVec,mulVec_zero] at e
    exact (mem_filter.mp hi).2 (by simpa only [if_pos rfl,Pi.zero_apply] using congrFun e i)
  · intro hv
    rw [combination]
    apply Submodule.sum_mem
    intro i _
    by_cases h : j ≤ w i
    · exact (T.fil j).smul_mem _ (T.decreasing h (C.mem i))
    · rw [hv i (lt_of_not_ge h),zero_smul]
      exact zero_mem _

theorem injective : Function.Injective C.U.mulVec := by
  intro x y he
  have h : C.U *ᵥ (x - y) = 0 := by rw [mulVec_sub,he,sub_self]
  apply sub_eq_zero.mp
  funext i
  exact (C.strict (x-y) (w i + 1)).mp (h.symm ▸ (T.fil (w i + 1)).zero_mem) i (by omega)

end Columns

end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.PullingBackTheGradedComparisonByAChangeOfCoordinates
section


/-! # Pullback of all the graded comparisons by an equivariant isomorphism -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace Filtered
variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    {b : I → H →* Eˣ} {w : I → ℤ}

namespace Comparison
variable (T : Comparison a B g) (P : (W → E) ≃ₗ[E] (W → E))

def pullFil (j : ℤ) := (T.fil j).comap P.toLinearMap

def pullAt (j : ℤ) : T.pullFil P j ≃ₗ[E] T.fil j where
  toFun x := ⟨P x.val,x.property⟩
  invFun x := ⟨P.symm x.val,by
    change P (P.symm x.val) ∈ T.fil j
    rw [P.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (P.symm_apply_apply x.val)
  right_inv x := Subtype.ext (P.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (P.map_add x.val y.val)
  map_smul' r x := Subtype.ext (P.map_smul r x.val)

theorem image_next (j : ℤ) :
    (nextPart (T.pullFil P) j).map (T.pullAt P j).toLinearMap = nextPart T.fil j := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    obtain ⟨y,rfl⟩ := (T.pullAt P j).surjective x
    exact ⟨y,hx,rfl⟩

def pull (hP : ∀ h x, P (a h *ᵥ x) = a h *ᵥ P x) : Comparison a B g where
  fil := T.pullFil P
  decreasing _ _ h := Submodule.comap_mono (T.decreasing h)
  stable j h x hx := by
    change P (a h *ᵥ x) ∈ T.fil j
    rw [hP]
    exact T.stable j h _ hx
  graded j := (Submodule.Quotient.equiv _ _ (T.pullAt P j) (T.image_next P j)).trans (T.graded j)
  natural j h x hx := by
    have hh : a h *ᵥ x ∈ T.pullFil P j := by
      change P (a h *ᵥ x) ∈ T.fil j
      rw [hP]
      exact T.stable j h _ hx
    have he : T.pullAt P j ⟨a h *ᵥ x,hh⟩ = ⟨a h *ᵥ P x,T.stable j h _ hx⟩ :=
      Subtype.ext (hP h x)
    change (T.graded j ((nextPart T.fil j).mkQ (T.pullAt P j ⟨_,hh⟩))).val =
      g.mapMatrix (B.a h) *ᵥ (T.graded j ((nextPart T.fil j).mkQ ⟨P x,hx⟩)).val
    rw [he]
    exact T.natural j h (P x) hx

end Comparison
end Filtered
end BUFM.Dwork.DualPair.Integral.Bundle

end
end
