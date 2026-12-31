import PencilCurveResidue
import PencilCurveDedekind

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]
variable [IsGalois L D]
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = norm z.v)
variable {r : ℕ} [NeZero m] (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

include hχ in
theorem coe_chi (u) : ((χ u):AlgebraicClosure L) ^ m = 1 :=
  congrArg (fun t : 𝓞 (AlgebraicClosure L) => (t:AlgebraicClosure L)) (hχ u)

include hr hs hq hw ho hd hn in
theorem galois_order (hl : ∀ u, ∃ x : D, algebraMap D (AlgebraicClosure L) x = χ u)
    {f : RingAt D m} (hf : f ≠ 0) (hwf : Window (-1) n f) :
    ∃ t : RingAt (AlgebraicClosure L) m, t^n = jacobiWord (fun u => (χ u:AlgebraicClosure L))
      (coe_chi χ hχ) n (norm z.v) (coeffMap (algebraMap D (AlgebraicClosure L)) m f)
        (coeffMap (geo z).toRingEquiv.toRingHom m
          (coeffMap (algebraMap D (AlgebraicClosure L)) m f)) := by
  letI : Field (smallRes z D) := Ideal.Quotient.field _
  obtain ⟨σ,hσ,hσ'⟩ := exists_sigma z D
  obtain ⟨j,hj⟩ := exists_res_inclusion z D r₀ hr hs
  obtain ⟨χ₀,hχ₀,hχ₁⟩ := lift_chi χ hχ hl
  have hχ₂ := reduce_chi z r₀ hs χ hw j hj χ₀ hχ₁
  let s := Fintype.card Fˣ
  have hc : Fintype.card Fˣ = s := rfl
  haveI : NeZero s := ⟨Fintype.card_pos.ne'⟩
  haveI : NeZero (s:smallRes z D) := ⟨m_nz j hc⟩
  haveI : NeZero (m:smallRes z D) := ⟨by
    intro h
    apply m_nz j hc
    rw [←hc,←hd,Nat.cast_mul,h,mul_zero]⟩
  haveI : NeZero (s:Fld (smallRes z D) s) :=
    ⟨m_nz (((inc (smallRes z D) s).comp (base (smallRes z D) s)).comp j) hc⟩
  have hn' : (n:smallRes z D) ≠ 0 := by
    rw [←map_natCast j]
    exact (map_ne_zero_iff _ j.injective).mpr hn
  haveI : Algebra.IsAlgebraic D (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.tower_top (K:=L) D
  have eq := hq.symm.trans (card_eq hc)
  rw [eq] at hσ' ⊢
  refine beta_order (D:=D) (Ideal.Quotient.mk (above z D)) (frobLift z D) σ hσ
    (geo z).toRingEquiv.toRingHom (lift_geo z) hd j hc hσ' χ₀ hχ₀ hχ₂ _ (coe_chi χ hχ)
    (fun u => congrArg (fun a : 𝓞 (AlgebraicClosure L) => (a:AlgebraicClosure L)) (hχ₁ u))
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker];exact above_ne z D)
    hn' (ζ:=-1) ho.neg_one_pow (by rw [map_neg,map_one]) hf ?_
  rwa [map_neg,map_one]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]
variable [IsGalois L D]
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = norm z.v)
variable {r : ℕ} [NeZero m] (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

/- Arithmetic Jacobi relation for all unramified Kummer classes of the projective
Fermat curve, with no dependence on the field of definition of the class. -/
include hr hs hq hw ho hd hn in
theorem galois_beta {a : RingAt (AlgebraicClosure L) m}
    (ha : a ≠ 0) (hwa : Window (-1) n a) :
    ∃ t : RingAt (AlgebraicClosure L) m, t^n = jacobiWord (fun u => (χ u:AlgebraicClosure L))
      (coe_chi χ hχ) n (norm z.v) a (coeffMap (geo z).toRingEquiv.toRingHom m a) := by
  obtain ⟨E,hE,hE',he,u,f,_,hu,hf,hwf⟩ := Window.small L ho.neg_one_pow hwa
    (Set.finite_range (fun u => (χ u:AlgebraicClosure L)))
  have h : u = -1 := Subtype.ext hu
  rw [h] at hwf
  haveI := NumberField.of_module_finite L E
  have hl (v : Fˣ) : ∃ x : E, algebraMap E (AlgebraicClosure L) x = χ v :=
    ⟨⟨χ v,he (Set.mem_range_self v)⟩,rfl⟩
  have hf' : f ≠ 0 := fun e => ha (by rw [←hf,e,map_zero])
  rw [←hf]
  exact galois_order z r₀ hr hs hq χ hχ hw ho hd hn hl hf' hwf


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.galois_beta
