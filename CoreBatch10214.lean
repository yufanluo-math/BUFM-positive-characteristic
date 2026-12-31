import CoreBatch10174
import CoreBatch00579
import CoreBatch00109


-- Positive.TheNaturalSemisimplePacketAndItsCenteredTwist
section


/-! # Both normalizations of the continuous semisimple representation and the trace identity -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable (D : RealizedPacket L χ V r)

/-- The uncentred representation on the same coefficient space, retaining
every position in every discrete string. -/
def RealizedPacket.natural : cmGroup ρ →* Matrix ι ι F :=
  Isobaric.basis D.blocks.U
    (discrete (CMChar ρ D.ε) D.blocks.s D.blocks.ψ D.blocks.b D.blocks.e)

omit [IsTopologicalRing F] in
theorem RealizedPacket.recover (g : cmGroup ρ) :
    r g = (D.ξ g.val).val • D.natural g := by
  exact DFunLike.congr_fun D.blocks.realization g

omit [IsTopologicalRing F] in
theorem RealizedPacket.untwist :
    D.natural = Isobaric.tensor (values ((CMChar ρ D.ξ)⁻¹)) r := by
  ext g : 1
  change D.natural g = ((D.ξ g.val)⁻¹).val • r g
  rw [D.recover g, smul_smul, ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

omit [IsTopologicalRing F] in
theorem RealizedPacket.semisimple : CompletelyReducible D.natural ∧ CompletelyReducible r := by
  have hs := D.blocks.toSpectrum.semisimple D.simple
  rw [D.untwist]
  exact ⟨hs.twist _,hs⟩

end BUFM.Primes.Marking.Ambient.Projection

end


noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable (D : RealizedPacket L χ V r)

theorem RealizedPacket.continuous_both : Continuous D.natural ∧ Continuous r := by
  have hc := D.blocks.continuous D.he D.hx
  refine ⟨?_,hc⟩
  rw [D.untwist]
  have ht : Continuous (values ((CMChar ρ D.ξ)⁻¹)) := by
    have h : Continuous fun g : cmGroup ρ ↦ values D.ξ (g.val⁻¹) :=
      D.hx.comp (continuous_subtype_val.inv)
    apply h.congr
    intro x
    change (D.ξ (x.val⁻¹)).val = ((D.ξ x.val)⁻¹).val
    rw [map_inv]
  exact ht.smul hc

omit [IsTopologicalRing F] in
include D in
theorem RealizedPacket.dual_trace (g : cmGroup ρ) :
    (r (cmConj L ρ g)).trace = CMFactor ρ χ g * (r g⁻¹).trace := by
  obtain ⟨U,_,h⟩ := D.polar
  rw [h,Matrix.trace_mul_comm,← Matrix.mul_assoc,U.inv_val,one_mul,
    Matrix.trace_smul,Matrix.trace_transpose,smul_eq_mul]

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SimultaneousAvoidanceWithOneGlobalIntertwiner
section




/-! # Changing the correcting characters with one global intertwiner for any finite set of places -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open BUFM.Isobaric.WeilFactors BUFM.PositiveBG.TraceCriterion
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable [NumberField K] [Nonempty ι] (D : DiscreteSource L χ V r)

/-- Remember the two actual normalizing characters of the original system. -/
def DiscreteSource.realizedPacket (h : V.Finite) : RealizedPacket L χ V r := by
  obtain ⟨ε,ξ,he,hx,hu,ht,A,H,P,U,rfl⟩ := D
  exact ⟨ε,ξ,he,hx,hu,ht,P.factors ξ U,fun i ↦ (P.piece i).simple,P.eliminates ξ U h H⟩

omit [IsTopologicalRing F] in
theorem DiscreteSource.natural_eq (h : V.Finite) :
    (D.realizedPacket h).natural = D.system.rep 1 D.U := by
  obtain ⟨ε,ξ,he,hx,hu,ht,A,H,P,U,rfl⟩ := D
  ext g : 1
  symm
  exact one_smul F _
end BUFM.Primes.Marking.Ambient.Projection

end


noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open BUFM.Isobaric.WeilFactors BUFM.PositiveBG.TraceCriterion
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
open Dwork.Hecke
variable {ε : GK K →* Fˣ} {A : DiscretePlaces ρ V ε}

omit [IsTopologicalRing F] in
theorem DiscretePlaces.System.semisimple (P : A.System L) (ξ : GK K →* Fˣ) (U : GL ι F) :
    CompletelyReducible (P.rep ξ U) :=
  (P.factors ξ U).toSpectrum.semisimple fun i ↦ (P.piece i).simple

variable [NumberField K] [Nonempty ι] [T2Space F]

theorem DiscretePlaces.System.isomorphic (P Q : A.System L) (U U' : GL ι F)
    (hV : V.Finite) (B : Primes.Ground L p ρ) (C : Chebotarev K) (he : Continuous (values ε)) :
    ∃ e : (ι → F) ≃ₗ[F] (ι → F), ∀ g x,
      e (P.rep 1 U g *ᵥ x) = Q.rep 1 U' g *ᵥ e x :=
  matrix_isomorphism (P.semisimple 1 U) (Q.semisimple 1 U')
    (P.independent Q 1 U U' hV B C he (continuous_const (y := (1 : F))))

theorem DiscreteSource.avoid_simultaneously (D : DiscreteSource L χ V r) (hV : V.Finite)
    (B : Primes.Ground L p ρ) (C : Chebotarev K) {H : Set (Place K)} (hH : H.Finite) :
    ∃ Q : D.places.System L, Disjoint H (AngularData.bad K Q.q) ∧
      ∃ e : (ι → F) ≃ₗ[F] (ι → F), ∀ g x,
        e ((D.realizedPacket hV).natural g *ᵥ x) = Q.rep 1 D.U g *ᵥ e x := by
  obtain ⟨Q,hQ⟩ := D.inputs.avoid hH
  rw [D.natural_eq]
  exact ⟨Q,hQ,D.system.isomorphic Q D.U D.U hV B C D.he⟩
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TheGaloisPacketOfOneSurvivingSystem
section



/-! # The Galois representation, the good locus, and equality of all residual characteristic polynomials -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable (D : RealizedPacket L χ V r)

theorem RealizedPacket.global_comparison [CharZero K] [Nonempty ι] [CharZero F] [T2Space F]
    [IsLocalRing O] (B : Primes.Ground L p ρ) (C : Chebotarev K)
    (hV : V.Finite) {Y : IntegralModelAt p r} (hY : Surviving (O:=O) Y V) :
    Continuous D.natural ∧ CompletelyReducible D.natural ∧
    Continuous r ∧ CompletelyReducible r ∧
    (∀ g : cmGroup ρ, r g = (D.ξ g.val).val • D.natural g) ∧
    CMUnramified V D.natural ∧ CMUnramified V r ∧
    (∀ g, (r (cmConj L ρ g)).trace = CMFactor ρ χ g * (r g⁻¹).trace) ∧
    ∀ g, (cmResidual ρ Y.j g).charpoly = ((residue Y.B).mapMatrix (Y.integral g)).charpoly := by
  have hu := D.unramified B C
  refine ⟨D.continuous_both.1,D.semisimple.1,D.continuous_both.2,D.semisimple.2,
    D.recover,?_,hu,D.dual_trace,hY.agrees.everywhere B C hV Y.adic⟩
  intro v hv w hw g hg
  have ht := hu v hv w hw g hg
  rwa [D.recover,(D.hu v hv).2 w hw g.val hg,Units.val_one,one_smul] at ht

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AwayComparisonOfOneGlobalRealization
section



/-! # Weil semisimplification at a split place away from the characteristic of the coefficients -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open BUFM.Isobaric.WeilFactors BUFM.PositiveBG.TraceCriterion
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable [NumberField K] [Nonempty ι] [T2Space F] [CharZero F]
    {W : Type u} [Group W] {J : Type u} [Fintype J] [DecidableEq J]

/-- Each place may use a different realization of the corrected cusps.
The left side always uses the original global Galois representation. -/
theorem DiscreteSource.compare_away (D : DiscreteSource L χ V r) (hV : V.Finite)
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (Q : D.places.System L)
    (π : W →* cmGroup ρ) (w : W →* Fˣ)
    (c : D.places.ranks.A → W → Fˣ) (tr : D.places.ranks.A → W → F)
    (Y : W →* Matrix J J F)
    (he : ∀ g, D.ε (π g).val = (w g ^ 2)⁻¹)
    (hs : ∀ i g, ((Q.piece i).s (π g)).trace =
      (w g ^ (D.places.ranks.a i - 1) * c i g).val * tr i g)
    (hp : ∀ i g, (Q.piece i).ψ (π g) = correcting (D.places.ranks.a i)
      (D.places.ranks.b i) (Fintype.card ι) (w g) (c i g))
    (hd : ∀ g, (Y g).trace =
      ∑ i, ∑ j : Fin (D.places.ranks.b i),
        (stringScalar (D.places.ranks.b i) j (w g)).val * tr i g) :
    Same (matrixObject ((D.realizedPacket hV).natural.comp π))
      (matrixObject (Isobaric.tensor (values (w ^ (Fintype.card ι - 1))) Y)) := by
  obtain ⟨e,heq⟩ := D.system.isomorphic Q D.U D.U hV B C D.he
  refine normalized_local_parameter D.places.ranks.e D.places.ranks.positive (CMChar ρ D.ε)
    (fun i ↦ (Q.piece i).s) (fun i ↦ (Q.piece i).ψ) D.U π w c tr Y _ ?_ he hs hp hd
  intro g
  rw [D.natural_eq]
  apply (transport_trace _ _ e (heq (π g))).trans
  exact congrArg Matrix.trace (one_smul F _)
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CoefficientComparisonOfOneGlobalRealization
section



/-! # The labelled weights and Weil semisimplification of the same Galois representation at a coefficient place -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open BUFM.Isobaric.WeilFactors BUFM.PositiveBG.TraceCriterion
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
variable [NumberField K] [Nonempty ι] [T2Space F] [CharZero F]
    {H W I : Type u} [Group H] [Group W]
open Periods.LocalComparison DeRhamData

theorem DiscreteSource.compare_primary
    (D : DiscreteSource L χ V r) (hV : V.Finite)
    (B : Primes.Ground L p ρ) (Z₀ : Chebotarev K) (Q : D.places.System L)
    (π : H →* cmGroup ρ) (e : ι ≃ Fin (Fintype.card ι))
    (A : DeRhamData H W I F) (Y : D.places.ranks.InfinityType I)
    (α : W →* F) (β : D.places.ranks.A → W →* F)
    (s : ∀ i, W →* Matrix (Fin (D.places.ranks.a i)) (Fin (D.places.ranks.a i)) F)
    (hε : A.line ((CMChar ρ D.ε).comp π) (fun _ ↦ -1) α)
    (hβ : ∀ i, A.line ((Q.piece i).ψ.comp π) (fun l ↦ Y.correction l i) (β i))
    (hc : ∀ i, A.realizes ((Q.piece i).s.comp π) (fun l ↦ counts (Y.weight l i)) (s i))
    (w : W →* Fˣ) (c : D.places.ranks.A → W → Fˣ) (tr : D.places.ranks.A → W → F)
    (M : W →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F)
    (he : ∀ g, α g = ((w g ^ 2)⁻¹).val)
    (hs : ∀ i g, (s i g).trace = (w g ^ (D.places.ranks.a i - 1) * c i g).val * tr i g)
    (hp : ∀ i g, β i g = (correcting (D.places.ranks.a i)
      (D.places.ranks.b i) (Fintype.card ι) (w g) (c i g)).val)
    (hd : ∀ g, (M g).trace = ∑ i, ∑ j : Fin (D.places.ranks.b i),
      (stringScalar (D.places.ranks.b i) j (w g)).val * tr i g) :
    ∃ (f : (ι → F) ≃ₗ[F] (ι → F)) (R : cmGroup ρ →* Matrix ι ι F)
      (P₀ : W →* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F),
      (∀ g x, f ((D.realizedPacket hV).natural g *ᵥ x) = R g *ᵥ f x) ∧
      A.realizes (reorder e (R.comp π))
        (fun _ ↦ counts (fun i : Fin (Fintype.card ι) ↦ (i.val : ℤ))) P₀ ∧
      Same (ofMatrix P₀) (ofMatrix (Isobaric.tensor (values (w ^ (Fintype.card ι - 1))) M)) := by
  obtain ⟨f,hf⟩ := D.system.isomorphic Q D.U 1 hV B Z₀ D.he
  refine ⟨f,Q.rep 1 1,orthogonal (e.symm.trans D.places.ranks.spread)
    (memberWeil α β s),?_,?_,?_⟩
  · rw [D.natural_eq]; exact hf
  · exact realize_packet (P:=Q.piece) (Y:=Y) e hε hβ hc
  · exact weil_at_prime e w c tr M he hs hp hd
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ResidualSemisimplificationOfEverySurvivingPacket
section



/-! # Residual semisimplification on the full CM subgroup for every surviving system -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix IsLocalRing Polar Isobaric
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] {χ : Z →* Oˣ}
    {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra O F]
    {r : cmGroup ρ →* Matrix ι ι F} {T : Type u} {L : Catalogue S T}
    [TopologicalSpace F] [IsTopologicalRing F] {V : Set (Place K)}
open Isobaric.WeilFactors

omit [IsTopologicalRing F] [TopologicalSpace F] in
theorem surviving_semisimplification [CharZero K] [IsLocalRing O]
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (hV : V.Finite)
    {Y : IntegralModelAt p r} (hY : Surviving (O:=O) Y V) :
    Same (matrixObject (cmResidual ρ Y.j))
      (matrixObject ((residue Y.B).mapMatrix.toMonoidHom.comp Y.integral)) :=
  matrix_criterion.mpr (hY.agrees.everywhere B C hV Y.adic)

theorem RealizedPacket.surviving [CharZero K] [Nonempty ι] [CharZero F] [T2Space F]
    [IsLocalRing O] (D : RealizedPacket L χ V r) (B : Primes.Ground L p ρ)
    (C : Chebotarev K) (hV : V.Finite) {Y : IntegralModelAt p r} (hY : Surviving (O:=O) Y V) :
    Continuous D.natural ∧ CompletelyReducible D.natural ∧
    Continuous r ∧ CompletelyReducible r ∧
    (∀ g : cmGroup ρ, r g = (D.ξ g.val).val • D.natural g) ∧
    CMUnramified V D.natural ∧ CMUnramified V r ∧
    (∀ g, (r (cmConj L ρ g)).trace = CMFactor ρ χ g * (r g⁻¹).trace) ∧
    Same (matrixObject (cmResidual ρ Y.j))
      (matrixObject ((residue Y.B).mapMatrix.toMonoidHom.comp Y.integral)) := by
  obtain ⟨h,hs,hc,hr,ht,h₀,h₁,hd,hf⟩ := D.global_comparison B C hV hY
  exact ⟨h,hs,hc,hr,ht,h₀,h₁,hd,matrix_criterion.mpr hf⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end
