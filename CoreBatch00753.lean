import CoreBatch00741
import CoreBatch00243
import CoreBatch00285
import CoreBatch00295
import CoreBatch00296


-- Positive.FermatOrigin
section




/-! # From the two good-reduction calculations to the common zero section -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Primes
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {D : Numbers} {e : ι ≃ Index D.r} {P : LinePaths pr D.m}
    {σ : GK L →* ℤ}
    {M : System (σ.comp pr) ι k} {R : System (σ.comp pr) ι k₁}

/-- The two coefficient systems can have different bad places. -/
def GoodOrigin (Q : FieldView L N) (P : LinePaths pr D.m)
    (e : ι ≃ Index D.r) (M : System (σ.comp pr) ι k) : Prop :=
  ∃ S : Set (Place N), S.Finite ∧ ∀ z : Frobenius N, z.v ∉ S →
    Nonempty (AtZero D e (M.mat (P.zero (Q.emb z.φ⁻¹))))

omit [NumberField L] in
theorem origin_pair (C : Chebotarev N) (hσ : σ.ker = Q.emb.range)
    (hM : IsLocallyConstant M.mat) (hR : IsLocallyConstant R.mat)
    (h₀ : GoodOrigin Q P e M) (h₁ : GoodOrigin Q P e R)
    (J : Comparison.Punctures D pr M R) :
    ∃ Z : Comparison.FermatPair e pr Q.emb σ M R, Z.atZero = P.zero ∧ Z.loops = J := by
  obtain ⟨S,hS,f⟩ := h₀
  obtain ⟨T,hT,g⟩ := h₁
  refine ⟨⟨P.zero,P.proj,fun _ ↦ rfl,hσ,P.cont.comp Q.continuous,hM,hR,J,
    geometricOutside (S ∪ T),C.dense_outside (hS.union hT),?_,?_⟩,rfl,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact f z (fun h ↦ hz (.inl h))
  · rintro _ ⟨z,hz,rfl⟩
    exact g z (fun h ↦ hz (.inr h))

end BUFM.PositiveBG

end
end


-- Positive.FullFermatOrigin
section




/-! # The full geometric trace at the actual reductions of the origin -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Primes Reduction
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {D : Numbers} {e : ι ≃ Index D.r} {P : LinePaths pr D.m}
    {σ : GK L →* ℤ}
    {M : System (σ.comp pr) ι k} {R : System (σ.comp pr) ι k₁}

def Realized (D : Numbers) (e : ι ≃ Index D.r) (A : GL ι k) (v : Place N) : Prop := by
  haveI := res_max v
  letI := Ideal.Quotient.field v.val
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  exact Nonempty (FullAtZero D e A (residueAt v))

def FullOrigin (Q : FieldView L N) (P : LinePaths pr D.m)
    (e : ι ≃ Index D.r) (M : System (σ.comp pr) ι k) : Prop :=
  ∃ S : Set (Place N), S.Finite ∧ ∀ z : Frobenius N, z.v ∉ S →
    z.v ∉ atPrime N D.m → Realized D e (M.mat (P.zero (Q.emb z.φ⁻¹))) z.v

omit [NumberField L] in
theorem FullOrigin.good {ζ : N} (h : FullOrigin Q P e M)
    (hζ : IsPrimitiveRoot ζ D.m) : GoodOrigin Q P e M := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨_,hS.union (bad_places N D),?_⟩
  intro z hz
  have hn : z.v ∉ atPrime N D.m := fun h ↦ hz (.inr h)
  haveI := res_max z.v
  letI := Ideal.Quotient.field z.v.val
  haveI := res_finite z.v
  letI := Fintype.ofFinite (residueAt z.v)
  have hd := congruent hζ z.v hn
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨T⟩ := h z (fun h ↦ hz (.inl h)) hn
  exact T.specializes hd

end BUFM.PositiveBG

end
end


-- Positive.OrientedResidue
section



/-! # The inverse cyclotomic identification at an unramified Fermat point -/
noncomputable section
namespace BUFM.PositiveBG.Orientation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Dwork Dwork.Fermat Dwork.Matching
variable {N E : Type u} [Field N] [NumberField N] [Field E] {ζ : N}
    {m : ℕ} [NeZero m] {ξ : E} (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    {v : Place N} (hv : v ∉ atPrime N m)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2600000

def unitRoot (hz : IsPrimitiveRoot ζ m) : OK N :=
  ⟨ζ,hz.isIntegral (NeZero.pos _)⟩

omit [NumberField N] in
theorem unit_primitive (hz : IsPrimitiveRoot ζ m) : IsPrimitiveRoot (unitRoot hz) m :=
  ⟨Subtype.ext hz.pow_eq_one,fun i hi ↦ hz.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩

variable [v.val.IsMaximal]
local instance atResidue (w : Place N) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

def tagRoot (v : Place N) [v.val.IsMaximal] (hz : IsPrimitiveRoot ζ m) :
    AlgebraicClosure (residueAt v) :=
  algebraMap (residueAt v) _ (Ideal.Quotient.mk v.val (unitRoot hz))

omit [NumberField N] in
theorem tag_primitive (hz : IsPrimitiveRoot ζ m) (hv : v ∉ atPrime N m) :
    IsPrimitiveRoot (tagRoot v hz) m := by
  have hn : (m : residueAt v) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  exact (reduce_primitive (Ideal.Quotient.mk v.val) hn (unit_primitive hz)).map_of_injective
    (algebraMap (residueAt v) (AlgebraicClosure (residueAt v))).injective

end BUFM.PositiveBG.Orientation

end
end
