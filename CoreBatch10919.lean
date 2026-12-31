import CoreBatch10902
import CoreBatch10918
import CoreBatch10394
import CoreBatch10382


-- SingleSymbols
section


/-! # Restriction from the normalized symbols alone

Use the unramified-character construction of ConductorProof instead of
the norm-subgroup existence assertion in SeparateComparisons. This
removes a potential circularity in the proof of existence.
-/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

def Normal : Prop := ∀ B : Layer (FractionRing R), ∃ e : Iso B, normalized e

variable {A B : Layer (FractionRing R)}
variable {H : Type u} [CommGroup H] [Finite H]
variable (F : Normal (R:=R))

theorem common_prime {e : Iso A} {f : Iso B} (he : normalized e) (hf : normalized f)
    (h : B.E ≤ A.E) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ x, art e x = (A.res α)⁻¹ ∧ art f x = (B.res α)⁻¹ := by
  obtain ⟨E,hE,ha,hi⟩ := Conductor.killing_field A hα
  obtain ⟨d,hd⟩ := integer_model E
  rw [← hd] at ha hi
  obtain ⟨β,hβ⟩ := ha
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_irreducible d.S
  have hb : ResiduePower R (d.resHom β) (Nat.card (ResidueField R)) := by rw [hβ]; exact hα
  have hb' : ResiduePower d.S β (Nat.card (ResidueField d.S)) := by
    rw [d.same_card β hb]
    exact (d.power_iff β _).mp hb
  have hu (γ : LocalGroup d.S) (hg : ResiduePower d.S γ 1) :=
    hi (d.resHom γ) ⟨γ,rfl⟩ ((d.power_iff γ 1).mpr hg)
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  rw [← hβ]
  exact ⟨d.norm (parameterUnit y hy),
    he d.j d.f d.relative d.over d.J hu β hb' y hy,
    hf d.j d.f d.relative d.over d.J (fun γ hg ↦ restrict_ker h (hu γ hg)) β hb' y hy⟩

include F in
/-- The full Frobenius coset generates every finite abelian quotient.
The quotient in question only needs the unramified part of the prime formula. -/
theorem detected (q : LocalGroup R →* H) (hq : IsLocallyConstant q)
    (hf : ∀ α : LocalGroup R, ResiduePower R α (Nat.card (ResidueField R)) → q α = 1) :
    ∀ g, q g = 1 := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  have hi (γ : LocalGroup R) (hγ : ResiduePower R γ 1) : q γ = 1 := by
    have h : ResiduePower R (γ*β) (Nat.card (ResidueField R)) := by
      letI := integral_local R (ValRing R)
      intro x
      have hg := hγ (integralAction β x)
      rw [pow_one] at hg
      exact hg.trans (hβ x)
    have ht := hf _ h
    rw [map_mul, hf _ hβ,mul_one] at ht
    exact ht
  obtain ⟨f,hf',he⟩ := Global.abelian (χ:=q) hq
  let t : Test (Target R) := { H:=H, χ:=f, locally:=hf' }
  let D := cut t
  have hD (a : LocalGroup R) : D.i (D.layer.res a) = q a := (D.eval _).trans (he _)
  have ht (a : LocalGroup R) (ha : q a = 1) : D.layer.res a = 1 :=
    D.inj ((hD a).trans (ha.trans (map_one _).symm))
  obtain ⟨e,hn⟩ := F D.layer
  have h₀ : art e = 1 := by
    apply ext_on_prime_elements
    intro π hπ
    rw [base_frobenius hn (fun g hg ↦ ht _ (hi g hg)) π hπ β hβ,
      ht β (hf β hβ), inv_one]
    rfl
  intro g
  obtain ⟨x,hx⟩ := onto e (D.layer.res g)
  rw [← hD,← hx,h₀, MonoidHom.one_apply,map_one]

include F in
/-- The symbols of two fields may be chosen independently. -/
theorem restriction {e : Iso A} {f : Iso B} (he : normalized e) (hf : normalized f)
    (h : B.E ≤ A.E) (x : (FractionRing R)ˣ) (a : LocalGroup R)
    (ha : A.res a = art e x) : B.res a = art f x := by
  letI : CommGroup B.Automorphism :=
    { (inferInstance : Group B.Automorphism) with mul_comm := B.ab }
  obtain ⟨g,hg⟩ := factor_onto _ (onto e) (art f) (by rw [kernel,kernel]; exact norm_le h)
  let p : LocalGroup R →* B.Automorphism := g.comp A.res
  let q : LocalGroup R →* B.Automorphism := B.res
  have hp : IsLocallyConstant p := A.locally.comp g
  have hq : IsLocallyConstant q := B.locally
  have hd : ∀ α : LocalGroup R, ResiduePower R α (Nat.card (ResidueField R)) →
      (p / q) α = 1 := by
    intro α hα
    obtain ⟨z,hz,hw⟩ := common_prime he hf h hα
    apply div_eq_one.mpr
    have hu : g ((A.res α)⁻¹) = (B.res α)⁻¹ := (congrArg g hz.symm).trans ((hg z).trans hw)
    rw [map_inv] at hu
    exact inv_injective hu
  have H₀ : g (A.res a) = B.res a := div_eq_one.mp (detected F (p/q) (hp.div hq) hd a)
  exact H₀.symm.trans ((congrArg g ha).trans (hg x))


def reciprocity : Reciprocity (FractionRing R) where
  symbol B := art (F B).choose
  onto B := onto _
  kernel B := kernel _
  restrict A B h := restriction F (F A).choose_spec (F B).choose_spec h

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- SharpenNorm
section


noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

/-- If one norm group is sufficiently small, an exact norm group
can be obtained by passing to a subfield. No openness is needed. -/
theorem sharpen (F : Normal (R:=R)) {D : Subgroup (FractionRing R)ˣ} [D.FiniteIndex]
    (A : Layer (FractionRing R)) (h : A.normGroup ≤ D) :
    ∃ B : Layer (FractionRing R), B.normGroup = D := by
  let p := QuotientGroup.mk' D
  letI : Finite ((FractionRing R)ˣ ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨e,he⟩ := F A
  obtain ⟨g,hg⟩ := factor_onto _ (onto e) p (by rw [kernel, QuotientGroup.ker_mk']; exact h)
  let q := g.comp A.res
  have hc : IsLocallyConstant q := A.locally.comp g
  obtain ⟨χ,hχ,hev⟩ := Global.abelian (H:=(FractionRing R)ˣ ⧸ D) (K:=FractionRing R) (χ:=q) hc
  let t : Test (Target R) := { H:=(FractionRing R)ˣ ⧸ D, χ:=χ, locally:=hχ }
  let C := cut t
  have eqv (a : LocalGroup R) : C.i (C.layer.res a) = g (A.res a) :=
    (C.eval _).trans (hev _)
  have hker : A.res.ker ≤ C.layer.res.ker := by
    intro a ha
    exact C.inj ((eqv a).trans ((congrArg g (show A.res a = 1 from ha)).trans
      ((map_one _).trans (map_one _).symm)))
  have hsub : C.layer.E ≤ A.E := by
    rw [A.ker,C.layer.ker] at hker
    rw [← fixedField_fixingSubgroup C.layer.E, ← fixedField_fixingSubgroup A.E]
    intro z hz a
    exact hz ⟨a.val,hker a.property⟩
  obtain ⟨j,hj⟩ := F C.layer
  refine ⟨C.layer, ?_⟩
  rw [← kernel j]
  ext x
  obtain ⟨a,ha⟩ := A.onto (art e x)
  have heq : C.i (art j x) = p x := by
    rw [← restriction F he hj hsub x a ha, eqv, ha,hg]
  rw [MonoidHom.mem_ker,← C.inj.eq_iff, heq,map_one]
  exact QuotientGroup.eq_one_iff _

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- KummerNorm
section





/-! # Existence of norm groups in the presence of roots of unity

Combine the Kummer character bound with the single normalized norm
isomorphism for the radical field. No existence theorem is assumed.
-/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

open BUFM.Kummer
variable (F : Normal (R:=R))
include F

theorem power_norm {n : ℕ} (hn : 0 < n)
    {ζ : FractionRing R} (hζ : IsPrimitiveRoot ζ n) :
    ∃ B : Layer (FractionRing R), B.normGroup = powGroup (FractionRing R) n := by
  haveI := finite_powers (R:=R) hn
  obtain ⟨L,fd,gal,⟨T,hT,hL⟩,hroot⟩ :=
    radical_extension (K:=FractionRing R) (AlgebraicClosure (FractionRing R)) hn
  let A : Layer (FractionRing R) := ⟨L,
    fun σ τ ↦ (kummer_comm_and_pow hζ hn hT hL σ τ).1⟩
  let P := powGroup (FractionRing R) n
  obtain ⟨e,_⟩ := F A
  have hle : P ≤ A.normGroup := by
    rw [← kernel e]
    rintro _ ⟨y,rfl⟩
    rw [MonoidHom.mem_ker,powMonoidHom_apply,map_pow]
    exact (kummer_comm_and_pow hζ hn hT hL (art e y) 1).2
  have hc : A.normGroup.index = Nat.card (L ≃ₐ[FractionRing R] L) :=
    Nat.card_congr e.toEquiv
  have hp : 0 < P.index := Nat.card_pos
  have ht : P.index ≤ A.normGroup.index := by
    rw [hc]
    exact index_bound hζ hn hroot
  have hr := Subgroup.relindex_mul_index hle
  have hl : P.relindex A.normGroup ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ (hp.trans_le ht)
    rw [hr,one_mul]
    exact ht
  have h1 : P.relindex A.normGroup = 1 := by
    rcases Nat.eq_zero_or_pos (P.relindex A.normGroup) with hz|hz
    · rw [hz, zero_mul] at hr
      exact (hp.ne' hr.symm).elim
    · exact le_antisymm hl hz
  exact ⟨A, le_antisymm (Subgroup.relindex_eq_one.mp h1) hle⟩

theorem kummer {n : ℕ} (hn : 0 < n) {ζ : FractionRing R} (hζ : IsPrimitiveRoot ζ n)
    {D : Subgroup (FractionRing R)ˣ} [D.FiniteIndex] (hD : ∀ x : (FractionRing R)ˣ, x^n ∈ D) :
    ∃ B : Layer (FractionRing R), B.normGroup = D := by
  obtain ⟨A,hA⟩ := power_norm F hn hζ
  apply sharpen F A
  rw [hA]
  rintro _ ⟨x,rfl⟩
  exact hD x

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- PrimeTests
section


/-! # Frobenius tests for individual finite quotient maps

The same prime tests apply to arbitrary finite characters, and can be
pulled through a finite change of the local base. This will give equivariance
without first invoking the existence theorem.
-/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single
variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
variable {H : Type u} [CommGroup H] [Finite H]

def Matches (q : LocalGroup R →* H) (θ : (FractionRing R)ˣ →* H) : Prop :=
  ∀ d : LocalSymbols.Comparison.Over R,
    (∀ γ : LocalGroup d.S, ResiduePower d.S γ 1 → q (d.resHom γ) = 1) →
    ∀ β : LocalGroup d.S, ResiduePower d.S β (Nat.card (ResidueField d.S)) →
    ∀ y : d.S, ∀ hy : Irreducible y, θ (d.norm (parameterUnit y hy)) = (q (d.resHom β))⁻¹

variable {q q' : LocalGroup R →* H} {θ : (FractionRing R)ˣ →* H}

theorem realize (F : Normal (R:=R)) (A : Layer (FractionRing R))
    (hA : A.normGroup = θ.ker) :
    ∃ q : LocalGroup R →* H, IsLocallyConstant q ∧ q.ker = A.res.ker ∧ Matches q θ := by
  obtain ⟨e,he⟩ := F A
  obtain ⟨g,hg⟩ := factor_onto _ (onto e) θ (by rw [kernel,hA])
  let p := g.comp A.res
  have hker : p.ker = A.res.ker := by
    ext x
    obtain ⟨v,hv⟩ := onto e (A.res x)
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change g (A.res x) = 1 ↔ A.res x = 1
    rw [← hv,hg,← MonoidHom.mem_ker,← MonoidHom.mem_ker, kernel,hA]
  refine ⟨p,A.locally.comp g,hker,?_⟩
  intro d hi β hb y hy
  letI := d.f.toAlgebra
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  have hu (γ : LocalGroup d.S) (hγ : ResiduePower d.S γ 1) : A.res (d.resHom γ) = 1 := by
    rw [← MonoidHom.mem_ker, ← hker]
    exact hi γ hγ
  have h := congrArg g (he d.j d.f d.relative d.over d.J hu β hb y hy)
  rw [hg,map_inv] at h
  exact h

theorem Matches.pull (h : Matches q θ) (j : R →+* S) (hj : j.Finite)
    (f : FractionRing R →+* FractionRing S) (hf : f.Finite)
    (he : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ J : FieldView (FractionRing R) (FractionRing S),
      Matches (q.comp J.emb) (θ.comp (Units.map (Algebra.norm (FractionRing R)))) := by
  letI := f.toAlgebra
  intro J d hu β hb y hy
  letI := d.f.toAlgebra
  letI := (d.f.comp f).toAlgebra
  haveI : IsScalarTower (FractionRing R) (FractionRing S) (FractionRing d.S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let t : LocalSymbols.Comparison.Over R := {
    S := d.S
    j := d.j.comp j
    finite := d.finite.comp hj
    f := d.f.comp f
    relative := d.relative.comp hf
    over := fun x ↦ by rw [RingHom.comp_apply,he,d.over,RingHom.comp_apply]
    J := J.tower d.J }
  have ht (γ : LocalGroup d.S) : J.emb (d.resHom γ) = t.resHom γ := J.tower_emb d.J γ
  have hn (x : (FractionRing d.S)ˣ) :
      Units.map (Algebra.norm (FractionRing R)) (d.norm x) = t.norm x :=
    Units.ext (Algebra.norm_norm (R:=FractionRing R) (S:=FractionRing S) (a:=x.val))
  simp only [MonoidHom.comp_apply, hn, ht] at hu ⊢
  exact h t hu β hb y hy

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- PrimeUniqueness
section


/-! # Detection by prime tests and uniqueness of finite characters -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

variable {H : Type u} [CommGroup H] [Finite H]
variable {q q' : LocalGroup R →* H} {θ : (FractionRing R)ˣ →* H}

theorem unramified_over (hc : IsLocallyConstant q) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ d : LocalSymbols.Comparison.Over R,
      (∀ γ : LocalGroup d.S, ResiduePower d.S γ 1 → q (d.resHom γ) = 1) ∧
      ∃ β : LocalGroup d.S, d.resHom β = α ∧ ResiduePower d.S β (Nat.card (ResidueField d.S)) := by
  obtain ⟨f,hf,he⟩ := Global.abelian (χ:=q) hc
  let t : Test (Target R) := { H:=H, χ:=f, locally:=hf }
  let D := cut t
  obtain ⟨E,hE,ha,hi⟩ := Conductor.killing_field D.layer hα
  obtain ⟨d,hd⟩ := integer_model E
  rw [← hd] at ha hi
  obtain ⟨β,hβ⟩ := ha
  refine ⟨d,?_, β,hβ,?_⟩
  · intro γ hg
    have h := hi (d.resHom γ) ⟨γ,rfl⟩ ((d.power_iff γ 1).mpr hg)
    exact ((D.eval _).trans (he _)).symm.trans ((congrArg D.i h).trans (map_one _))
  · have hb : ResiduePower R (d.resHom β) (Nat.card (ResidueField R)) := by rw [hβ];exact hα
    rw [d.same_card β hb]
    exact (d.power_iff β _).mp hb

theorem Matches.unique (F : Normal (R:=R)) (h1 : Matches q θ) (h2 : Matches q' θ)
    (hc : IsLocallyConstant q) (hc' : IsLocallyConstant q') : q = q' := by
  apply MonoidHom.ext
  intro x
  have h : IsLocallyConstant (q.prod q') := hc.prodMk hc'
  suffices hh : ∀ a : LocalGroup R, ResiduePower R a (Nat.card (ResidueField R)) →
      (q/q') a = 1 from div_eq_one.mp (detected F (q/q') (hc.div hc') hh x)
  intro a ha
  obtain ⟨d,hd,b,hb,hb'⟩ := unramified_over h ha
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_irreducible d.S
  have u := h1 d (fun γ hγ ↦ congrArg Prod.fst (hd γ hγ)) b hb' y hy
  have v := h2 d (fun γ hγ ↦ congrArg Prod.snd (hd γ hγ)) b hb' y hy
  rw [← hb]
  exact div_eq_one.mpr (inv_injective (u.symm.trans v))

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- SymbolMotion
section


/-! # Conjugation of a finite symbol by a change of local coordinates -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

structure Motion (S : Type u) [CommRing S] [IsDomain S] where
  j : S →+* S
  finite : j.Finite
  f : FractionRing S ≃+* FractionRing S
  over : ∀ x, f (into S x) = into S (j x)
  J : letI := f.toRingHom.toAlgebra
      FieldView (FractionRing S) (FractionRing S)

variable (m : Motion R)
abbrev Motion.act : LocalGroup R →* LocalGroup R :=
  letI := m.f.toRingHom.toAlgebra
  m.J.emb

theorem norm_twist {K : Type u} [Field K] (e : K ≃+* K) (x : K) :
    e (@Algebra.norm K K _ _ e.toRingHom.toAlgebra x) = x := by
  have h : ((algebraMap K K).comp e.toRingHom) = e.toRingHom := by rfl
  have h' := @Algebra.norm_eq_of_ringEquiv K K K _ _ _ e.toRingHom.toAlgebra
    (Algebra.id K) e h x
  refine h'.trans ?_
  simpa using (Algebra.norm_algebraMap (L:=K) x)

variable {H : Type u} [CommGroup H] [Finite H]
variable {q : LocalGroup R →* H} {θ : (FractionRing R)ˣ →* H}

theorem Matches.invariant (F : Normal (R:=R)) (h : Matches q θ) (hc : IsLocallyConstant q)
    (hθ : ∀ x, θ (Units.map m.f.toMonoidHom x) = θ x) (a : LocalGroup R) :
    q (m.act a) = q a := by
  have hf : m.f.toRingHom.Finite := RingHom.Finite.of_surjective _ m.f.surjective
  have hm : Matches (q.comp m.act) θ := by
    letI := m.f.toRingHom.toAlgebra
    have h' := h.pull m.j m.finite m.f.toRingHom hf m.over m.J
    have heq : θ.comp (Units.map (Algebra.norm (FractionRing R) (S:=FractionRing R))) = θ := by
      apply MonoidHom.ext
      intro x
      rw [MonoidHom.comp_apply,← hθ (Units.map (Algebra.norm (FractionRing R)) x)]
      exact congrArg θ (Units.ext (norm_twist m.f x.val))
    rw [heq] at h'
    exact h'
  have ht : Continuous m.act := by
    letI := m.f.toRingHom.toAlgebra
    exact m.J.continuous
  exact DFunLike.congr_fun (hm.unique F h (hc.comp_continuous ht) hc) a

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- IntegralMotion
section


/-! # A field automorphism of a finite extension preserves its integers -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single
variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
variable {H : Type u} [CommGroup H] [Finite H]

variable (j : R →+* S) (hj : j.Finite)
    (f : FractionRing R →+* FractionRing S) (he : ∀ x, f (into R x) = into S (j x))
include hj he

theorem integral_stable :
    letI := f.toAlgebra
    ∀ σ : FractionRing S ≃ₐ[FractionRing R] FractionRing S,
      ∀ x : S, ∃ y : S, into S y = σ (into S x) := by
  letI := f.toAlgebra
  letI := j.toAlgebra
  haveI : IsScalarTower R S (FractionRing S) := inferInstance
  haveI : Module.Finite R S := hj
  intro σ x
  have h : (algebraMap R (FractionRing S)).comp (RingHom.id R) =
      σ.toRingEquiv.toRingHom.comp (algebraMap R (FractionRing S)) := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      IsScalarTower.algebraMap_apply R S (FractionRing S)]
    change into S (j a) = σ (into S (j a))
    rw [← he]
    exact (σ.commutes (into R a)).symm
  have hi : IsIntegral R (into S x) := (show IsIntegral R x from Algebra.IsIntegral.isIntegral x).map
    (IsScalarTower.toAlgHom R S (FractionRing S))
  have hv : IsIntegral R (σ (into S x)) := IsIntegral.map_of_comp_eq _ _ h hi
  exact (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance (hv.tower_top (A:=S))

theorem integral_change :
    letI := f.toAlgebra
    ∀ σ : FractionRing S ≃ₐ[FractionRing R] FractionRing S,
      ∃ h : S →+* S, h.Finite ∧ ∀ x, σ (into S x) = into S (h x) := by
  letI := f.toAlgebra
  intro σ
  choose b hb using integral_stable j hj f he σ
  let h : S →+* S := {
    toFun := b
    map_one' := into_inj (by rw [hb,map_one,map_one])
    map_zero' := into_inj (by rw [hb,map_zero,map_zero])
    map_mul' x y := into_inj (by rw [hb,map_mul,map_mul,map_mul,hb,hb])
    map_add' x y := into_inj (by rw [hb,map_add,map_add,map_add,hb,hb]) }
  refine ⟨h, RingHom.Finite.of_surjective h ?_, fun x ↦ (hb x).symm⟩
  intro y
  obtain ⟨x,hx⟩ := integral_stable j hj f he σ.symm y
  exact ⟨x,into_inj ((hb x).trans ((congrArg σ hx).trans (σ.apply_symm_apply _)))⟩

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- LocalConjugation
section


/-! # Conjugation in the absolute group above a finite Galois extension -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 365000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single
variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
variable {H : Type u} [CommGroup H] [Finite H]

set_option linter.unusedSectionVars false

theorem twisted_view {K L : Type u} [Field K] [Field L] (f : K →+* L)
    (c : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (hc : ∀ x, algebraMap L _ (f x) = c (algebraMap K _ x)) :
    letI := f.toAlgebra
    ∃ J : FieldView K L, ∀ a x, c (actOn (J.emb a) x) = actOn a (c x) := by
  letI := f.toAlgebra
  let J : FieldView K L := ⟨{ c with commutes' := fun x ↦ (hc x).symm }⟩
  exact ⟨J,J.compat⟩

theorem make_motion (j : S →+* S) (hj : j.Finite)
    (f : FractionRing S ≃+* FractionRing S) (hf : ∀ x, f (into S x) = into S (j x))
    (c : AlgebraicClosure (FractionRing S) ≃+* AlgebraicClosure (FractionRing S))
    (hc : ∀ x, algebraMap (FractionRing S) _ (f x) = c (algebraMap (FractionRing S) _ x)) :
    ∃ m : Motion S, m.f = f ∧ ∀ a x, c (actOn (m.act a) x) = actOn a (c x) := by
  obtain ⟨J,hJ⟩ := twisted_view f.toRingHom c hc
  exact ⟨⟨j,hj,f,hf,J⟩,rfl,hJ⟩

theorem conjugation (j : R →+* S) (hj : j.Finite)
    (f : FractionRing R →+* FractionRing S) (he : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ [g : IsGalois (FractionRing R) (FractionRing S)]
      (V : FieldView (FractionRing R) (FractionRing S)) (s : GK (FractionRing R)),
      ∃ m : Motion S,
        (∀ x : (FractionRing S)ˣ, Units.map (Algebra.norm (FractionRing R)) (Units.map m.f.toMonoidHom x) =
          Units.map (Algebra.norm (FractionRing R)) x) ∧
        (∀ a, V.emb (m.act a) = s * V.emb a * s⁻¹) := by
  letI := f.toAlgebra
  intro g V s
  let c := V.e.autCongr (actOn s⁻¹)
  let σ := c.restrictNormal (FractionRing S)
  obtain ⟨h, hh, ht⟩ := integral_change j hj f he σ
  obtain ⟨m,hm,ha⟩ := make_motion h hh σ.toRingEquiv ht c.toRingEquiv
    (fun x ↦ c.restrictNormal_commutes (FractionRing S) x)
  refine ⟨m,?_,?_⟩
  · intro x
    rw [hm]
    exact Units.ext (Algebra.norm_eq_of_algEquiv σ x.val)
  intro a
  have hc (x) : c.toRingEquiv (V.e x) = V.e (actOn s⁻¹ x) :=
    congrArg (fun z ↦ V.e (actOn s⁻¹ z)) (V.e.symm_apply_apply x)
  have hconj : s⁻¹ * V.emb (m.act a) = V.emb a * s⁻¹ := by
    apply AlgEquiv.ext
    intro x
    change actOn s⁻¹ (actOn (V.emb (m.act a)) x) = actOn (V.emb a) (actOn s⁻¹ x)
    apply V.e.injective
    rw [← hc, V.compat, ha, hc, V.compat]
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using congrArg (s * ·) hconj

end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- RedIBLattice
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin
open SinglePlace.BaseChange.Conjugation

def moved (s : L ≃ₐ[ℚ] L) (x : lattice L) : lattice L := fun v =>
  (source_over s v).ring (x (source s v))

def productLattice (K : Type u) [Field K] [NumberField K] [Algebra K L] (x : lattice L) :
    lattice L := ∏ s : L ≃ₐ[K] L, moved (s.restrictScalars ℚ) x

lemma moved_principal (s : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    moved s (CMNorm.principal x) = CMNorm.principal (RingOfIntegers.mapRingHom s x) := by
  funext v
  rfl

lemma principal_prod {I : Type u} (T : Finset I) (x : I → 𝓞 L) :
    CMNorm.principal (∏ i ∈ T, x i) = ∏ i ∈ T, CMNorm.principal (x i) := by
  funext v
  rw [Finset.prod_apply]
  exact map_prod (PlaceRing.incl v.val) _ _

lemma product_principal [IsGalois K L] (x : 𝓞 L) :
    productLattice K (CMNorm.principal x) ∈ Set.range (from_base K L) := by
  let b := ∏ s : L ≃ₐ[K] L, RingOfIntegers.mapRingHom (s.restrictScalars ℚ) x
  have hb : algebraMap K L (Algebra.norm K x.val) = b.val := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact (map_prod (algebraMap (𝓞 L) L) (fun s : L ≃ₐ[K] L => RingOfIntegers.mapRingHom (s.restrictScalars ℚ) x) Finset.univ).symm
  have hi : IsIntegral ℤ (Algebra.norm K x.val) :=
    (isIntegral_algebraMap_iff (algebraMap K L).injective).mp (hb.symm ▸ b.prop)
  let z : 𝓞 K := ⟨Algebra.norm K x.val,hi⟩
  have he : Split.basic K L z = b := Subtype.ext hb
  refine ⟨CMNorm.principal z,?_⟩
  unfold productLattice
  simp_rw [moved_principal]
  rw [← principal_prod]
  funext v
  change PlaceRing.incl v.val (Split.basic K L z) = PlaceRing.incl v.val b
  rw [he]

lemma all_products [IsGalois K L] (x : lattice L) :
    productLattice K x ∈ Set.range (from_base K L) := by
  have hc : Continuous (from_base K L) :=
    continuous_pi fun v ↦ (Split.cont (v:=Reduction.below K v) (w:=v) rfl).comp
      (continuous_apply (Reduction.below K v))
  have hm (s : L ≃ₐ[ℚ] L) : Continuous (moved s) :=
    continuous_pi fun v => (source_over s v).continuous.comp (continuous_apply (source s v))
  have ht : Continuous (productLattice K (L:=L)) :=
    continuous_finset_prod _ fun _ _ => hm _
  have he : Set.range (CMNorm.principal (L:=L)) ⊆
      (productLattice K) ⁻¹' Set.range (from_base K L) := by
    rintro _ ⟨a,rfl⟩
    exact product_principal a
  exact closure_minimal he ((isCompact_range hc).isClosed.preimage ht) (dense_principal L x)

end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBFinite
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation

lemma assemble_moved (s : L ≃ₐ[ℚ] L) (x : lattice L) :
    assemble (moved s x) = transform s (assemble x) := by
  apply FiniteAdeleRing.ext L
  intro i
  let v := FiniteUnits.place i
  let w := source s v
  let h := source_over s v
  change (FiniteUnits.equiv v (h.ring (x w))).val = h.field (FiniteUnits.equiv w (x w)).val
  rw [h.field_val]
  change _ = (FiniteUnits.equiv v
    (h.ring ((FiniteUnits.equiv w).symm (FiniteUnits.equiv w (x w))))).val
  rw [RingEquiv.symm_apply_apply]

lemma assemble_mul (x y : lattice L) :
    assemble (x * y) = assemble x * assemble y := by
  apply FiniteAdeleRing.ext L
  intro i
  let v := FiniteUnits.place i
  change (FiniteUnits.equiv v (x v * y v)).val = _
  rw [map_mul]
  rfl

lemma assemble_prod {I : Type u} (T : Finset I) (f : I → lattice L) :
    assemble (∏ i ∈ T, f i) = ∏ i ∈ T, assemble (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    apply FiniteAdeleRing.ext L
    intro i
    let v := FiniteUnits.place i
    change (FiniteUnits.equiv v 1).val = _
    rw [map_one]
    rfl
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,assemble_mul,ih]

def productFinite (K : Type u) [Field K] [NumberField K] [Algebra K L] :
    Ideles L →* Ideles L where
  toFun t := ∏ s : L ≃ₐ[K] L, move (s.restrictScalars ℚ) t
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul,Finset.prod_mul_distrib]

lemma scaledProduct (K : Type u) [Field K] [NumberField K] [Algebra K L] (t : Ideles L) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : lattice L,
      assemble (productLattice K x) = n * (productFinite K t).val := by
  obtain ⟨n,hn,x,hx⟩ := CMNorm.clear t
  have he : assemble x = n * t.val := by
    apply FiniteAdeleRing.ext L
    intro i
    exact hx (FiniteUnits.place i)
  refine ⟨n ^ Fintype.card (L ≃ₐ[K] L),pow_ne_zero _ hn,x,?_⟩
  unfold productLattice
  rw [assemble_prod]
  simp_rw [assemble_moved,he,map_mul,map_intCast]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Int.cast_pow]
  exact congrArg (((n : FiniteRing L) ^ Fintype.card (L ≃ₐ[K] L)) * ·)
    (map_prod (Units.coeHom (FiniteRing L))
      (fun s : L ≃ₐ[K] L => move (s.restrictScalars ℚ) t) Finset.univ).symm

variable [IsGalois K L]

lemma finite_preimage_val (t : Ideles L) :
    ∃ z : FiniteRing K, adeles K L z = (productFinite K t).val := by
  obtain ⟨n,hn,x,hx⟩ := scaledProduct K t
  obtain ⟨y,hy⟩ := all_products (K:=K) x
  have e : adeles K L (assemble y) = n * (productFinite K t).val :=
    (assemble_base K L y).trans ((congrArg assemble hy).trans hx)
  exact ⟨_,cancel_integer (adele K) (adeles K L) (assemble y) _ n hn e⟩

lemma finite_preimage (t : Ideles L) :
    ∃ z, IdeleBase.base K L z = productFinite K t := by
  obtain ⟨z,hz⟩ := finite_preimage_val (K:=K) t
  obtain ⟨w,hw⟩ := finite_preimage_val (K:=K) t⁻¹
  rw [map_inv] at hw
  have h₁ : z * w = 1 := by
    apply inj_adeles K L
    rw [map_mul,hz,hw,map_one]
    exact (productFinite K t).mul_inv
  have h₂ : w * z = 1 := by
    apply inj_adeles K L
    rw [map_mul,hz,hw,map_one]
    exact (productFinite K t).inv_mul
  exact ⟨⟨z,w,h₁,h₂⟩,Units.ext hz⟩

def normFinite (K : Type u) [Field K] [NumberField K] [Algebra K L] [IsGalois K L] :
    Ideles L →* Ideles K where
  toFun t := (finite_preimage (K:=K) t).choose
  map_one' := by
    apply IdeleBase.injective K L
    rw [(finite_preimage (K:=K) (L:=L) 1).choose_spec,map_one,map_one]
  map_mul' x y := by
    apply IdeleBase.injective K L
    rw [map_mul (IdeleBase.base K L),(finite_preimage (K:=K) x).choose_spec,
      (finite_preimage (K:=K) y).choose_spec,(finite_preimage (K:=K) (x*y)).choose_spec,map_mul]

theorem normFinite_spec (t : Ideles L) :
    IdeleBase.base K L (normFinite K t) = productFinite K t :=
  (finite_preimage (K:=K) t).choose_spec

theorem normFinite_continuous : Continuous (normFinite K (L:=L)) := by
  haveI := top_ideles L
  apply (IdeleBase.topology (F:=K) (L:=L)).continuous_iff.mpr
  have he : IdeleBase.base K L ∘ normFinite K = productFinite K := funext normFinite_spec
  rw [he]
  exact continuous_finset_prod _ fun _ _ => move_continuous _


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBChinese
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


namespace UnitCount
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
variable {n : ℕ} {π : R}


open NumberField

theorem local_power (v : Place K) (hn : 0 < n) :
    ∃ k : ℕ, small n (O v) = maximalIdeal (O v) ^ k := by
  obtain ⟨q,hq⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x:=(n : O v))).mp (Nat.cast_ne_zero.mpr hn.ne')) hq
  rw [← Ideal.span_singleton_pow,← hq.maximalIdeal_eq] at hm
  exact ⟨m,hm⟩

lemma chinese (S : Finset (Place K)) (hn : 0 < n) (x : (v : ↥S) → O v.val) :
    ∃ a : 𝓞 K, ∀ v : ↥S, Ideal.Quotient.mk (small n (O v.val)) (PlaceRing.incl v.val.val a) =
      Ideal.Quotient.mk (small n (O v.val)) (x v) := by
  choose k hk using fun v : ↥S => local_power v.val hn
  let I (a : ↥S) : Ideal (𝓞 K) := a.val.val ^ k a
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro a b hab
    haveI : (show Ideal (𝓞 K) from a.val.val).IsMaximal := res_max a.val
    haveI : (show Ideal (𝓞 K) from b.val.val).IsMaximal := res_max b.val
    exact (Ideal.isCoprime_of_isMaximal (I:=show Ideal (𝓞 K) from a.val.val)
      (J:=show Ideal (𝓞 K) from b.val.val)
      (fun e => hab (Subtype.ext (Subtype.ext e)))).pow
  obtain ⟨a,ha⟩ := Ideal.quotientInfToPiQuotient_surj hp
    (fun v : ↥S => PlaceRing.eval v.val.val (k v) (x v))
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨y,?_⟩
  intro v
  rw [Ideal.Quotient.eq,hk,← eval_kernel,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact congrFun ha v

def residues (n : ℕ) (v : Place K) : (𝓞 K ⧸ small n (𝓞 K)) →+* (O v ⧸ small n (O v)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (PlaceRing.incl v.val)) (by
    intro a ha
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [RingHom.comp_apply,map_mul,map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

theorem onto (S : Finset (Place K)) (hn : 0 < n) :
    Function.Surjective (fun a : 𝓞 K ⧸ small n (𝓞 K) => fun v : ↥S => residues n v.val a) := by
  intro x
  choose t ht using (fun v : ↥S => Ideal.Quotient.mk_surjective (x v))
  obtain ⟨a,ha⟩ := chinese S hn t
  exact ⟨Ideal.Quotient.mk _ a,funext fun v => (ha v).trans (ht v)⟩

lemma ordinary (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (𝓞 K ⧸ small n (𝓞 K)) = n ^ finrank ℚ K := by
  unfold small
  rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply,Ideal.absNorm_span_singleton]
  rw [← map_natCast (algebraMap ℤ (𝓞 K)),Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis ℤ (𝓞 K)),← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ (𝓞 K)),RingOfIntegers.rank]
  rw [Int.natAbs_pow,Int.natAbs_natCast]

lemma product_bound (S : Finset (Place K)) (hn : 0 < n) :
    (∏ v : ↥S, beta (O v.val) n) ≤ n ^ finrank ℚ K := by
  haveI : Finite (𝓞 K ⧸ small n (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _
    (mt (Ideal.span_singleton_eq_bot (x:=(n : 𝓞 K))).mp (Nat.cast_ne_zero.mpr hn.ne'))
  haveI (v : ↥S) : Fintype (O v.val ⧸ small n (O v.val)) :=
    letI := small_finite (O v.val) hn
    Fintype.ofFinite _
  have h := Nat.card_le_card_of_surjective _ (onto S hn)
  rw [ordinary,Nat.card_eq_fintype_card,Fintype.card_pi] at h
  simp only [beta,Nat.card_eq_fintype_card]
  exact h

end UnitCount


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBCharacters
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


/-- Reciprocity for finite abelian extensions, separated from existence of
class fields for prescribed open subgroups. -/
def Symbols (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (Z : FieldView K L), commutative K L →
      ∃ r, Artin P Z r ∧ r.ker = classNorm K L

def NormGroup (D : Subgroup (classes K)) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L), commutative K L ∧ D = classNorm K L

def placeClass (v : Place K) (x : (panel v).Fˣ) : classes K :=
  project K (finitePart K (slot v x))

variable {H : Type u} [CommGroup H]

/-- The two maps have the same values at each finite place. -/
def Matches (P : LocalSymbols.{u}) (r : classes K →* H) (q : GK K →* H) : Prop :=
  ∀ (v : Place K) (x : (panel v).Fˣ) (σ : GK K),
    projection (GK K) σ = P.contribution v x → r (placeClass v x) = q σ

lemma Matches.unique {r s : classes K →* H} {q : GK K →* H} (h : Matches P r q)
    (k : Matches P s q) (hr : IsLocallyConstant r) (hs : IsLocallyConstant s) : r = s := by
  apply classes_ext hr hs
  intro v x
  obtain ⟨σ,hσ⟩ := Global.projection_onto K (P.contribution v x)
  exact (h v x σ hσ).trans (k v x σ hσ).symm

lemma Symbols.to_classes (S : Symbols P K) (q : GK K →* H) (hq : IsLocallyConstant q) :
    ∃ r : classes K →* H, IsLocallyConstant r ∧ Matches P r q ∧ NormGroup r.ker ∧
      r.range = q.range := by
  obtain ⟨Y⟩ := realization (H:=q.ker) (hq.isOpen_fiber 1)
  letI := galois (χ:=q) (Z:=Y.view) Y.image
  obtain ⟨a,ha,ha'⟩ := faithful (χ:=q) (Z:=Y.view) Y.image
  have hA : commutative K Y.E := by
    intro s t
    apply ha
    rw [map_mul,map_mul,mul_comm]
  obtain ⟨r,hr,hk⟩ := S Y.E Y.view hA
  refine ⟨a.comp r,hr.smooth.comp a,?_,⟨Y.E,inferInstance,inferInstance,inferInstance,inferInstance,hA,?_⟩,?_⟩
  · intro v x σ hσ
    rw [placeClass,MonoidHom.comp_apply,hr.compatible v x σ hσ,ha']
  · rw [← hk]
    ext t
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,map_eq_one_iff _ ha]
  ext u
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨σ,hσ⟩ := Step.onto Y.view (r t)
    exact ⟨σ,(ha' σ).symm.trans (congrArg a hσ)⟩
  rintro ⟨σ,rfl⟩
  obtain ⟨t,ht⟩ := hr.onto (Step.restriction Y.view σ)
  exact ⟨t,(congrArg a ht).trans (ha' σ)⟩

theorem Symbols.kernel (S : Symbols P K) {r : classes K →* H} {q : GK K →* H}
    (hr : IsLocallyConstant r) (hq : IsLocallyConstant q) (h : Matches P r q) :
    NormGroup r.ker ∧ r.range = q.range := by
  obtain ⟨s,hs,hm,hN,he⟩ := S.to_classes q hq
  exact (h.unique hm hr hs).symm ▸ (show NormGroup s.ker ∧ s.range = q.range from ⟨hN,he⟩)

lemma Symbols.realize (S : Symbols P K) {r : classes K →* H} (_hr : IsLocallyConstant r)
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hc : commutative K L) (h : classNorm K L ≤ r.ker) :
    ∃ q : GK K →* H, IsLocallyConstant q ∧ Matches P r q := by
  let Z := FieldView.choose K L
  obtain ⟨s,hs,hk⟩ := S L Z hc
  obtain ⟨f,hf⟩ := through s hs.onto r (hk.le.trans h)
  refine ⟨f.comp (Step.restriction Z),(restrict_locally Z).comp f,?_⟩
  intro v x σ hσ
  rw [← hf,placeClass,hs.compatible v x σ hσ]
  rfl


lemma quotient_target {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) (hD : IsOpen (D : Set G)) :
    ∃ (H : Type u) (_ : CommGroup H) (r : G →* H), IsLocallyConstant r ∧ r.ker = D := by
  exact ⟨G ⧸ D, inferInstance,QuotientGroup.mk' D,smoothQuotient D hD id,QuotientGroup.ker_mk' D⟩

theorem Symbols.sharpen (S : Symbols P K) {D : Subgroup (classes K)}
    (hD : IsOpen (D : Set (classes K)))
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hc : commutative K L) (h : classNorm K L ≤ D) : NormGroup D := by

  obtain ⟨H,hH,r,hr,hk⟩ := quotient_target (G:=classes K) D hD
  rw [← hk] at h ⊢
  obtain ⟨q,hq,he⟩ := S.realize hr L hc h
  exact (S.kernel hr hq he).1

end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBDetect
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable {H : Type u} [CommGroup H]

lemma Symbols.detect (S : Symbols P K)
    {q : GK K →* H} (hq : IsLocallyConstant q)
    (h : ∀ (v : Place K) (x : (panel v).Fˣ), ∃ a : GK K,
      projection _ a = P.contribution v x ∧ q a = 1) : q = 1 := by
  obtain ⟨r,hr,hm,_,he⟩ := S.to_classes q hq
  have hr' : r = 1 := by
    apply classes_ext hr (hr.comp fun _ => (1 : H))
    intro v x
    obtain ⟨a,ha,ht⟩ := h v x
    exact (hm v x a ha).trans ht
  apply MonoidHom.ext
  intro a
  have ha : q a ∈ r.range := by rw [he]; exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := ha
  rw [← hb,hr']
  rfl

lemma Symbols.agree (S : Symbols P K)
    {p q : GK K →* H} (hp : IsLocallyConstant p) (hq : IsLocallyConstant q)
    (h : ∀ (v : Place K) (x : (panel v).Fˣ), ∃ a : GK K,
      projection _ a = P.contribution v x ∧ p a = q a) : p = q := by
  apply div_eq_one.mp
  refine S.detect (q:=p/q) (hp.div hq) ?_
  intro v x
  obtain ⟨a,ha,hb⟩ := h v x
  exact ⟨a,ha,div_eq_one.mpr hb⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBDual
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


namespace Counting

variable {G H I A : Type u} [CommGroup G] [CommGroup H] [Field A]

lemma paired_kernel (f : G →* H) (r : G →* (I → Aˣ))
    (hd : ∀ i j, (∀ a : G, r a i = r a j) → i = j)
    (hc : Finite (f.prod r).range ∧ Nat.card (f.prod r).range ≤ Nat.card I) :
    r.ker ≤ f.ker := by
  let p := f.prod r
  haveI : Finite p.range := hc.1
  have hm (x : p.range) : x.val.2 ∈ r.range := by
    obtain ⟨x,a,rfl⟩ := x
    exact ⟨a,rfl⟩
  let s (x : p.range) : r.range := ⟨x.val.2,hm x⟩
  have hs : Function.Surjective s := by
    rintro ⟨_,a,rfl⟩
    exact ⟨⟨p a,a,rfl⟩,rfl⟩
  haveI : Finite r.range := Finite.of_surjective s hs
  let e (i : I) : r.range →* Aˣ :=
    { toFun := fun x => x.val i, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective e := fun i j he =>
    hd i j fun a => DFunLike.congr_fun he (⟨r a,a,rfl⟩ : r.range)
  obtain ⟨hF,he⟩ := BUFM.Kummer.bound_characters r.range A
  have hle : Nat.card I ≤ Nat.card r.range := (Nat.card_le_card_of_injective e hi).trans he
  have hCard := le_antisymm (hc.2.trans hle) (Nat.card_le_card_of_surjective s hs)
  letI := Fintype.ofFinite p.range
  letI := Fintype.ofFinite r.range
  have hbi : Function.Bijective s := (Fintype.bijective_iff_surjective_and_card s).mpr
    ⟨hs,by simpa only [Nat.card_eq_fintype_card] using hCard⟩
  intro a ha
  have heq : (⟨p a,a,rfl⟩ : p.range) = 1 := hbi.injective (Subtype.ext ha)
  exact congrArg (fun z : p.range => z.val.1) heq

lemma smooth_pi {X : Type u} [TopologicalSpace X] {Y : Type u} [Finite I]
    (f : X → I → Y) (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have he : ∀ᶠ y in 𝓝 x, ∀ i, f y i = f x i :=
    Filter.eventually_all.mpr (fun i => (h i).eventually_eq x)
  exact he.mono fun _ hy => funext hy

variable {r : classes K →* G} {q : GK K →* G} {f : classes K →* H}

theorem sharpen (S : Symbols P K) (hr : IsLocallyConstant r) (hq : IsLocallyConstant q)
    (him : Matches P r q) (hf : IsLocallyConstant f) (hk : r.ker ≤ f.ker) : NormGroup f.ker := by
  have he := (S.kernel hr hq him).2
  let p := q.codRestrict r.range (fun a => by rw [he]; exact ⟨a,rfl⟩)
  have hp : IsLocallyConstant p := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    filter_upwards [hq.eventually_eq a] with b hb
    exact Subtype.ext hb
  obtain ⟨t,ht⟩ := through r.rangeRestrict r.rangeRestrict_surjective f
    (fun a ha => hk (show r a = 1 from congrArg Subtype.val ha))
  have hm : Matches P f (t.comp p) := by
    intro v x g hg
    rw [← ht,MonoidHom.comp_apply]
    exact congrArg t (Subtype.ext (him v x g hg))
  exact (S.kernel hf (hp.comp t) hm).1

end Counting


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBInfinite
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


def under (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (j : Emb L) : Emb K := j.comp (IsScalarTower.toAlgHom ℚ K L)

lemma onto_under (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Function.Surjective (under K (L:=L)) := by
  intro j
  letI := j.toAlgebra
  let t : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨t.toRingHom.toRatAlgHom, AlgHom.ext (fun a => t.commutes a)⟩

def above (L : Type u) [Field L] [NumberField L] [Algebra K L] (j : Emb K) : Emb L :=
  (onto_under K L j).choose

theorem above_spec (j : Emb K) : under K (above L j) = j :=
  (onto_under K L j).choose_spec

theorem extendArch_injective : Function.Injective (extendArch L (K:=K)) := by
  intro x y h
  apply Subtype.ext
  funext j
  obtain ⟨r,rfl⟩ := onto_under K L j
  exact congrArg (fun a : components L => a.val r) h

variable [IsGalois K L]

lemma align {i j : Emb L} (h : under K i = under K j) :
    ∃ σ : L ≃ₐ[K] L, i.comp (σ.restrictScalars ℚ).toAlgHom = j := by
  letI : Algebra K ℂ := (under K i).toAlgebra
  letI : Algebra L ℂ := i.toAlgebra
  letI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : L →ₐ[K] ℂ := { j.toRingHom with commutes' := fun x => DFunLike.congr_fun h.symm x }
  exact ⟨f.restrictNormal' L,AlgHom.ext (f.restrictNormal_commutes L)⟩

lemma product_above (b : fullGroup L) (i : Emb L) :
    infinityAt (above L (under K i)) (productFull K b) = infinityAt i (productFull K b) := by
  obtain ⟨σ,h⟩ := align (above_spec (L:=L) (under K i))
  exact (congrArg (fun j => infinityAt j (productFull K b)) h).symm.trans
    (product_infinite_fixed b _ σ) |>.symm

def normInfinite (K : Type u) [Field K] [NumberField K] [Algebra K L] [IsGalois K L]
    (b : fullGroup L) : components K where
  val j := infinityAt (above L j) (productFull K b)
  property j := by
    have eq : mate j = under K (mate (above L j)) :=
      congrArg mate (above_spec (L:=L) j).symm
    change (infinityAt (above L (mate j)) (productFull K b)).val = conj (infinityAt (above L j) (productFull K b)).val
    rw [eq,product_above]
    exact (productFull K b).2.property _

lemma normInfinite_spec (b : fullGroup L) :
    extendArch L (normInfinite K b) = (productFull K b).2 :=
  Subtype.ext (funext (product_above b (K:=K)))

theorem normInfinite_continuous : Continuous (normInfinite K (L:=L)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun b : fullGroup L => infinityAt (above L j) (productFull K b))
  simp_rw [product_arch]
  exact continuous_finset_prod _ fun s _ =>
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBFull
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


lemma extend_injective : Function.Injective (extendFull K L) := by
  intro x y h
  exact Prod.ext (IdeleBase.injective K L (congrArg Prod.fst h))
    (extendArch_injective (L:=L) (congrArg Prod.snd h))

variable [IsGalois K L]

def normPair (K : Type u) [Field K] [NumberField K] [Algebra K L] [IsGalois K L] (b : fullGroup L) :
    fullGroup K := (normFinite K b.1,normInfinite K b)

theorem normPair_spec (b : fullGroup L) :
    extendFull K L (normPair K b) = productFull K b :=
  Prod.ext ((normFinite_spec b.1).trans (product_finite b).symm) (normInfinite_spec b)

def normFull (K : Type u) [Field K] [NumberField K] [Algebra K L] [IsGalois K L] :
    fullGroup L →* fullGroup K where
  toFun := normPair K
  map_one' := by
    apply extend_injective (L:=L)
    rw [normPair_spec,map_one]
    simp [productFull]
  map_mul' x y := by
    apply extend_injective (L:=L)
    rw [map_mul,normPair_spec,normPair_spec,normPair_spec]
    simp only [productFull,map_mul,Finset.prod_mul_distrib]

theorem normFull_spec (b : fullGroup L) :
    extendFull K L (normFull K b) = productFull K b := normPair_spec b

theorem normFull_continuous : Continuous (normFull K (L:=L)) :=
  (normFinite_continuous.comp continuous_fst).prodMk normInfinite_continuous

theorem normFull_extend (a : fullGroup K) :
    normFull K (extendFull K L a) = a ^ finrank K L := by
  apply extend_injective (L:=L)
  rw [normFull_spec]
  exact ((norm_formula _ _).mp (extend_norm (L:=L) a)).symm

theorem normFull_diagonal (x : Lˣ) :
    normFull K (Infinity.principal L x) ∈ (Infinity.principal K).range := by
  let b := ∏ s : L ≃ₐ[K] L, Dwork.Hecke.conjugate (s.restrictScalars ℚ) x
  have hb : productFull K (Infinity.principal L x) = Infinity.principal L b := by
    unfold productFull b
    rw [map_prod]
    exact Finset.prod_congr rfl (fun s _ => conjugate_diagonal _ _)
  have h : ∀ s : L ≃ₐ[K] L, s b.val = b.val := by
    intro s
    let j : Emb L := IsAlgClosed.lift
    apply fixed_at_embedding b j s
    rw [← hb,product_infinite_fixed]
  obtain ⟨a,ha⟩ := descend_unit b h
  refine ⟨a,extend_injective (L:=L) ?_⟩
  rw [extend_diagonal,ha,normFull_spec,hb]

def normClass (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : classes L →* classes K :=
  QuotientGroup.map _ _ (normFull K) (by rintro _ ⟨x,rfl⟩; exact normFull_diagonal x)

theorem normClass_project (b : fullGroup L) :
    normClass K L (project L b) = project K (normFull K b) := rfl

theorem normClass_continuous : Continuous (normClass K L) := by
  apply (QuotientGroup.isQuotientMap_mk (Infinity.principal L).range).continuous_iff.mpr
  exact (project_cont K).comp normFull_continuous

theorem normClass_extend (a : classes K) :
    normClass K L (extendClass K L a) = a ^ finrank K L := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range a
  change normClass K L (extendClass K L (project K a)) = (project K a) ^ finrank K L
  rw [extend_project,normClass_project,normFull_extend,map_pow]

theorem normClass_range : (normClass K L).range = classNorm K L := by
  ext t
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range t
  change project K a ∈ (normClass K L).range ↔ project K a ∈ classNorm K L
  rw [classNorm_iff]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal L).range b
    change project K (normFull K b) = project K a at hb
    obtain ⟨u,hu⟩ := (QuotientGroup.eq (s:=(Infinity.principal K).range)
      (a:=normFull K b) (b:=a)).mp hb
    refine ⟨u,b,(norm_formula _ _).mpr ?_⟩
    rw [hu,mul_comm,← div_eq_mul_inv,div_div_cancel,normFull_spec]
  rintro ⟨u,b,h⟩
  have he : a / Infinity.principal K u = normFull K b :=
    extend_injective (L:=L) (((norm_formula _ _).mp h).trans (normFull_spec b).symm)
  exact ⟨project L b,by rw [normClass_project,← he,map_div,project_principal,div_one]⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
