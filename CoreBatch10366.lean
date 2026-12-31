import CoreBatch10316
import CoreBatch10341
import CoreBatch00391
import CoreBatch10288
import CoreBatch10345
import CoreBatch10299
import CoreBatch10351
import CoreBatch10276
import CoreBatch00746
import CoreBatch10294
import CoreBatch10356
import CoreBatch00364
import CoreBatch10297
import CoreBatch00204
import CoreBatch10335
import CoreBatch10350
import Mathlib.AlgebraicGeometry.EllipticCurve.Group


-- Positive.SphericalAfterRaising
section



/-! # Sphericity off the prescribed set and the auxiliary coordinates -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

variable {m : ℕ} (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)

open Isobaric
variable (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
    (Z₀ : Subgroup (Panel.ProductGroup (markedFamily u) ι))

theorem raised_away :
    D.D.LevelAway (expand S (N.run.y m)) (D.level X sp u H Y Z₀) := by
  letI := D.actNew sp u
  let S' := expand S (N.run.y m)
  have ht (v) (hv : v ∉ S') : v ∉ S := fun h ↦ hv (Or.inl h)
  have h₀ := (D.D.base_away S').refine (D.c X) H (fun v hv ↦ D.primary_away X (ht v hv))
  have h₁ := h₀.refine (D.o X) Y (fun v hv ↦ D.old_away X (ht v hv))
  exact h₁.refine (D.q sp u) Z₀ (fun v hv ↦ (D.fresh sp u).avoid D.D
    (fun he ↦ hv (Or.inr he)))

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PullbackOfPeriodFunctors
section



/-! # Change of the realization basis of the inverse period functor -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}

open Isobaric BUFM.Periods.LocalComparison
omit [Fintype I]
variable {Y : Ambient κ B ν Φ}

def Ambient.Inverse.pullback (P : GL ι F) (D : Y.Inverse M θ (Isobaric.basis P r) L) :
    Y.Inverse M θ r L where
  image C a b := (D.image C a b).map P.inv.mulVecLin
  rank C a b := (D.rank C a b).trans (congrArg (Fintype.card (S × Y.P.J) * ·)
    (Submodule.equivMapOfInjective P.inv.mulVecLin
      (Theory.backward_injective P) (D.image C a b)).finrank_eq)
  stable C a b := Theory.stable_pull P (D.stable C a b)
  mono C a b D' e f h := Submodule.map_mono (D.mono C a b D' e f h)
  line C a b D' e f U V z φ w δ hc hd hy ht :=
    D.line C a b D' e f U V z φ w δ hc hd hy (Theory.scalar_pull P ht)

variable [Group I] {u : I →* G} {ε : I → F} {a : ℕ → F}

def InOneBasis.pullback (P : GL ι F) (D : InOneBasis κ (Isobaric.basis P r) u ε ν a θ) :
    InOneBasis κ r u ε ν a θ where
  M := D.M
  monodromy := D.monodromy
  S := D.S
  B := D.B
  Y := D.Y
  inBasis := D.inBasis
  L := D.L
  realize := D.realize.pullback P
  laws := D.laws

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AmbientOnIsomorphismClasses
section



/-! # Ambient filtered comparison on the isomorphism class -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Module
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 320000

variable {H I S F : Type u} {ι : Type v} {κ : Type w} [Group H] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {q n : ℕ}
    {r : H →* Matrix ι ι F} {T : Theory H I S F}

namespace Theory

theorem lift_basis (e : ι ≃ κ) (U : GL κ F) (r : H →* Matrix ι ι F) :
    ∃ P : GL ι F, basis U (reorder e r) = reorder e (basis P r) := by
  let f := reindexAlgEquiv F F e
  refine ⟨Units.map f.symm.toMonoidHom U,MonoidHom.ext (fun g ↦ ?_)⟩
  change U.val * f (r g) * U.inv = f (f.symm U.val * r g * f.symm U.inv)
  rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

open Weil.Splitting.Spectral
variable {p : ℕ} [Fact p.Prime] {k : ℤ_[p] →+* F} [Group I]
    {u : I →* H} {ε : I → F} {ν : Slope F q}

theorem ambient_saturated (h : T.ambient k u ε ν) : T.saturated.ambient k u ε ν := by
  intro ι _ _ _ e r x hx hr τ a ha hs
  obtain ⟨U,hU⟩ := hx
  obtain ⟨P,he⟩ := lift_basis e U r
  rw [he] at hU
  obtain ⟨D⟩ := h e _ x hU hr τ a ha hs
  exact ⟨D.pullback P⟩

end Theory
end BUFM.Periods.LocalComparison

end
end


-- Positive.SteinbergPacketComparison
section


/-! # Local--global compatibility above the coefficient prime and the integral lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

/-- The comparison for one semisimple model is enough for all realizations. -/
abbrev Packets.filtered (D : Packets.{u}) : Prop := D.filteredAt

namespace OtherSpectra
variable {Y : OtherSpectra.{u}} {D : Packets.{u}}

theorem correspondence (A : Arithmetic.{u}) (hi : Y.includes D)
    (hq : Y.quadratic D) (ht : Y.twists) (hu : Y.uniqueness D) (hc : D.filtered) :
    Correspondence (D.projections (Y.spectra D)) :=
  ⟨into_polarized hi,to_cm A hq,finite_twist ht D,descend hu,by_models Y hc A.fields.split⟩

end OtherSpectra

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.JointFilteredParameters
section




/-! # Conditional consequences from cuspidal parameters and the filtered comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.compatibility D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_filtered_parameters : Torsion.{u,u} :=
  torsion_from_cyclic_induction E L T (Y.spectra Ψ) Ψ
    (BaseChange.OtherSpectra.correspondence E hi hq ht hu hk) h₂ D hL hd hr
    Λ A S T₀ (Hodge.parameters B) h hc (Hodge.restricts B) g R Δ₀ c r r' I e M

theorem away_from_filtered_parameters : Unramified.{u,u} :=
  away (torsion_from_filtered_parameters E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_filtered_parameters : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_filtered_parameters E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.JointLocalRelator
section



/-! # Conditional consequences using only the classical local relator at coefficient primes -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.compatibility D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_local_relator : Torsion.{u,u} :=
  torsion_from_filtered_parameters E (L.local_laws E) T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_local_relator : Unramified.{u,u} :=
  away (torsion_from_local_relator E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_local_relator : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_local_relator E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.ARepresentationOnTheFibreOverZero
section


/-! # Recovering the restricted representation from the lifted circles -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable [NeZero m] {M : Type v} [Monoid M] (v : ZMod m → G)

theorem residue_add {B : M} (hB : B ^ m = 1) (i j : ZMod m) :
    B ^ (i+j).val = B ^ i.val * B ^ j.val := by
  rw [← pow_add,pow_eq_pow_mod (i.val+j.val) hB,← ZMod.val_natCast,Nat.cast_add,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem residue_step {B : M} (hB : B ^ m = 1) (i : ZMod m) :
    B ^ (-(i-1)).val = B * B ^ (-i).val := by
  rw [neg_sub,sub_eq_add_neg,residue_add hB]
  have he : B ^ (1 : ZMod m).val = B := by
    rw [← Nat.cast_one (R:=ZMod m),ZMod.val_natCast,← pow_eq_pow_mod 1 hB,pow_one]
  rw [he]

theorem on_fibre (s : G →* M) (r : Words.{u} →* M) (hB : r inverseZero ^ m = 1)
    (hc : ∀ i : ZMod m, s (v i) =
        r inverseZero ^ i.val * r atOne * r inverseZero ^ (-i).val)
    (x : Words.{u}) (y : ZMod m × G) :
    let f := fun z : ZMod m × G ↦ r inverseZero ^ (-z.1).val * s z.2
    f (lift v x y) = r x * f y := by
  let f := fun z : ZMod m × G ↦ r inverseZero ^ (-z.1).val * s z.2
  change f (lift v x y) = r x * f y
  induction x using word_induction generalizing y with
  | h1 => simp
  | hb =>
    rw [lift,read_zero]
    change r inverseZero ^ (-(y.1-1)).val * s y.2 = _
    rw [residue_step hB,mul_assoc]
  | hc =>
    rw [lift,read_one]
    change r inverseZero ^ (-y.1).val * s (v y.1 * y.2) = _
    rw [map_mul,hc,← mul_assoc,← mul_assoc,← mul_assoc,← residue_add hB,
      neg_add_cancel,ZMod.val_zero,pow_zero,one_mul,mul_assoc]
  | hi x ih =>
    have h := ih (lift v x⁻¹ y)
    rw [map_inv,Equiv.Perm.apply_inv_self] at h
    rw [map_inv,h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  | hm x z hx hz =>
    rw [map_mul,Equiv.Perm.mul_apply,hx,hz,map_mul,mul_assoc]

theorem restricted (s : G →* M) (r : Words.{u} →* M) (hB : r inverseZero ^ m = 1)
    (hc : ∀ i : ZMod m, s (v i) =
        r inverseZero ^ i.val * r atOne * r inverseZero ^ (-i).val)
    (t : Cover.{u} m) : s (transport v t) = r t.val := by
  have h := on_fibre v s r hB hc t.val (0,1)
  rw [closed_lift v t] at h
  simpa [transport] using h
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.SchreierWordsForThePowerCover
section


/-! # Schreier words for the cyclic power cover -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]


def rebase (i : ZMod m) (x : Words.{u}) : Words.{u} :=
  inverseZero ^ (i - offset m x).val * x * (inverseZero ^ i.val)⁻¹

theorem rebase_mul (i : ZMod m) (x y : Words.{u}) :
    rebase i (x*y) = rebase (i - offset m y) x * rebase i y := by
  unfold rebase
  rw [offset_mul,sub_sub,add_comm (offset m y)]
  group

theorem rebase_inv (i : ZMod m) (x : Words.{u}) :
    rebase i x⁻¹ = (rebase (i + offset m x) x)⁻¹ := by
  unfold rebase
  rw [offset_inv,sub_neg_eq_add,add_sub_cancel_right]
  group

theorem at_puncture (i : ZMod m) : rebase i atOne = (small.{u} m i.val).val := by
  have h : offset m atOne.{u} = 0 := by rw [offset,winding,read_one];rfl
  rw [rebase,h,sub_zero]
  rfl

variable [NeZero m]

theorem at_origin : rebase (0 : ZMod m) inverseZero = (aboutZero.{u} m).val := by
  have h : offset m inverseZero.{u} = 1 := by rw [offset,winding,read_zero];rfl
  rw [rebase,h,zero_sub,ZMod.val_zero,pow_zero,inv_one,mul_one,← pow_succ]
  have hd : (-1 : ZMod m).val + 1 = m := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rw [ZMod.val_neg_one]
  rw [hd]
  rfl

theorem between (i : ZMod m) (hi : i ≠ 0) : rebase i inverseZero.{u} = 1 := by
  have hx := (ZMod.val_ne_zero i).mpr hi
  have hlt := i.val_lt
  haveI : Fact (1 < m) := ⟨by omega⟩
  have h : offset m inverseZero.{u} = 1 := by rw [offset,winding,read_zero];rfl
  have ht : (i-1).val + 1 = i.val := by
    have he := ZMod.val_one m
    rw [ZMod.val_sub (by omega),he]
    omega
  rw [rebase,h,← pow_succ,ht,mul_inv_cancel]
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.GeneratorsForThePuncturedPowerCover
section


/-! # A finite set of generators for the punctured cover -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable [NeZero m]

theorem all_rebased (S : Subgroup Words.{u}) (hz : (aboutZero m).val ∈ S)
    (hr : ∀ i : ZMod m, (small m i.val).val ∈ S) (x : Words.{u}) (i : ZMod m) :
    rebase i x ∈ S := by
  induction x using word_induction generalizing i with
  | h1 => simpa [rebase,offset] using S.one_mem
  | hb =>
    by_cases hi : i = 0
    · rw [hi,at_origin]; exact hz
    · rw [between i hi];exact S.one_mem
  | hc => rw [at_puncture];exact hr i
  | hi x ih => rw [rebase_inv];exact S.inv_mem (ih _)
  | hm x y hx hy => rw [rebase_mul];exact S.mul_mem (hx _) (hy _)

theorem by_circles (S : Subgroup (Cover.{u} m)) (hz : aboutZero m ∈ S)
    (hr : ∀ i : ZMod m, small m i.val ∈ S) (x : Cover.{u} m) : x ∈ S := by
  have h := all_rebased (S.map (Cover m).subtype) (m:=m) ⟨_,hz,rfl⟩
    (fun i ↦ ⟨_,hr i,rfl⟩) x.val 0
  have he : offset m x.val = 0 := by
    rw [offset,show winding m x.val = 1 from x.property]
    rfl
  rw [rebase,he,sub_zero,ZMod.val_zero,pow_zero,one_mul,inv_one,mul_one] at h
  obtain ⟨y,hy,hy'⟩ := h
  exact (show y = x from Subtype.ext hy') ▸ hy
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.IntertwiningOnTheGeneratorsOfACyclicCover
section


/-! # Intertwining on the generators of a cyclic cover -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E : Type v} [Field E]

def intertwining (A : G →* Matrix I I E) (H : G →* Matrix J J E)
    (X : Matrix I J E) : Subgroup G where
  carrier := {x | A x * X = X * H x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change A x * X = X * H x at hx
    change A y * X = X * H y at hy
    change A (x*y) * X = X * H (x*y)
    rw [map_mul,map_mul,Matrix.mul_assoc,hy,← Matrix.mul_assoc,hx,Matrix.mul_assoc]
  inv_mem' := by
    intro x hx
    change A x * X = X * H x at hx
    change A x⁻¹ * X = X * H x⁻¹
    have h := congrArg (fun Y ↦ A x⁻¹ * Y * H x⁻¹) hx
    dsimp only at h
    rw [← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one] at h
    exact h.symm

theorem on_generators [NeZero m]
    (A : Cover.{u} m →* Matrix I I E) (H : Cover.{u} m →* Matrix J J E) (X : Matrix I J E)
    (h₀ : A (aboutZero m) * X = X * H (aboutZero m))
    (hc : ∀ i : ZMod m, A (small m i.val) * X = X * H (small m i.val))
    (t : Cover.{u} m) : A t * X = X * H t :=
  by_circles (intertwining A H X) h₀ hc t
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.LocalAlgebraicWeilCharacter
section


/-! # Rank one with an arbitrary integral weight and unramified smooth part -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.LocalWeil
open Primes Reduction Isobaric Periods.LocalComparison
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 310000

variable {K F S : Type u} [Field K] [NumberField K] [Field F] [TopologicalSpace F] [Fintype S]
    {R : ReciprocitySystem.{u}} {W : Reciprocity R} {z : Frobenius K}
    {A : Theory (decomp z.w) (inertia z.w) S F} {D : S → (panel z.v).Fˣ →* Fˣ}

theorem Generators.line [ContinuousMul F] [HasContinuousInv₀ F] (h : Generators W z A D)
    (ξ : decomp z.w →* Fˣ) (hc : Continuous (values ξ)) (a : S → ℤ) (c : Fˣ)
    (hx : ∀ g : group z, let u := (W.atFrob z).toUnits g
      ξ (Subgroup.inclusion (inside z) g) = c ^ (panelVal z.v).order u / ∏ i, D i u ^ a i) :
    A.character ξ ⟨a,c.val,fun _ ↦ 1⟩ := by
  apply Lines.complete (Y:=tests W z D) (a:=a) (c:=c) (fun i ↦ (h.lubinTate i).both) h.zero
  refine ⟨hc,?_⟩
  rintro _ _ _ ⟨g,rfl,rfl,rfl⟩
  exact hx g

end BUFM.PositiveBG.PlaceRing.LocalWeil

end
end


-- Positive.SerreTorsionIndex
section




/-! # Serre's uniform index bound in place of residual surjectivity -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace Elliptic
variable {k G F : Type u} [Field k] [Group G] [Field F] {p : ℕ} [Fact p.Prime]
    {ρ : G →* (Two k)ˣ} {M : Two k}

/-- Serre, Invent. Math. 15 (1972), p. 259, assertion (1), restricted to
prime torsion on any one non-CM elliptic curve, together with the Weil pairing.
There is no surjectivity or determinant hypothesis. -/
def BoundedIndex.{a} : Prop :=
  ∀ (F : Type a) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∃ b : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
      ∃ U : GK F →* (Two (PrimeField.{a} p))ˣ,
        IsLocallyConstant U ∧ U.range.index ≤ b ∧ Nonempty (Pairing U)

theorem BoundedIndex.images (h : BoundedIndex.{u}) : LargeEllipticImages.{u} := by
  intro F _ _ hF
  obtain ⟨b,hb⟩ := h F hF
  refine ⟨b,?_⟩
  intro p _ hp
  obtain ⟨U,hl,hi,⟨P⟩⟩ := hb p
  have he : Function.Surjective (epsilon F p) := by
    intro x
    obtain ⟨v,hv,_⟩ := FieldView.place_over F p
    obtain ⟨w,hw⟩ := prime_above v
    obtain ⟨g,_,hg⟩ := Rational.rational_inertia F hF p v hv w hw x
    exact ⟨g,hg⟩
  have hf : Function.Surjective U := by
    apply full (lt_of_le_of_lt hi hp)
    intro x
    obtain ⟨a,ha⟩ := (Units.mapEquiv (identify p).toMulEquiv).surjective x
    obtain ⟨g,hg⟩ := PositiveBG.SinglePlace.Induction.onto_bar he a
    exact ⟨g,by rw [P.determinant,hg]; exact congrArg Units.val ha⟩
  exact ⟨dual.comp U,hl.comp dual,dual_surjective.comp hf,dual_criterion P⟩

end Elliptic
end BUFM.Dwork.Binary

end
end


-- Positive.JointTorsionIndex
section



/-! # Conditional BUFM from a uniform torsion index bound and the Weil pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.compatibility D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_torsion_index : Torsion.{u,u} :=
  torsion_from_local_relator E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S.images T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_torsion_index : Unramified.{u,u} :=
  away (torsion_from_torsion_index E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_torsion_index : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_torsion_index E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.JointLocalGlobal
section



/-! # The conditional consequences with complex local parameters and the Weil--Deligne comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_local_global : Torsion.{u,u} :=
  torsion_from_torsion_index E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr.compatibility
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_local_global : Unramified.{u,u} :=
  away (torsion_from_local_global E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_local_global : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_local_global E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.JointHyperspecial
section



/-! # Finite image using the integral unitary model of the identity form -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.classical) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_hyperspecial : Torsion.{u,u} :=
  torsion_from_local_global E L T Y Ψ hi hq ht hu hk h₂ D hL (hd.descends E) hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_hyperspecial : Unramified.{u,u} :=
  away (torsion_from_hyperspecial E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_hyperspecial : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_hyperspecial E L T Y Ψ hi hq ht hu hk h₂ D hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.SerresCurveOfDiscriminantThirtySeven
section



/-! # Serre's curve of conductor 37 and its geometric points -/
noncomputable section
namespace BUFM.Dwork.Binary.Elliptic
open Matrix Module IsLocalRing Reduction Primes WeierstrassCurve
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 310000

namespace Curve
variable {F : Type u} [Field F] {p : ℕ} [Fact p.Prime]

/-- The model of Serre, Inventiones 15 (1972), Section 5.5.6. -/
def model (F : Type u) [Field F] : WeierstrassCurve F :=
  ⟨0,0,1,-1,0⟩

theorem discriminant : (model F).Δ = (37:F) := by
  norm_num [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,model]

theorem elliptic [CharZero F] : (model F).IsElliptic := by
  rw [isElliptic_iff,discriminant,isUnit_iff_ne_zero]
  norm_num

abbrev Points (F : Type u) [Field F] := Affine.Point ((model F).baseChange (AlgebraicClosure F))

abbrev Torsion (F : Type u) [Field F] (p : ℕ) :=
  Induction.bounded p (Points F)

def move (g : GK F) : Points F →+ Points F :=
  Affine.Point.map (W':=model F) g.toAlgHom

theorem move_one (x : Points F) : move 1 x = x :=
  Affine.Point.map_id (W':=model F) x

theorem move_mul (g h : GK F) (x : Points F) : move (g*h) x = move g (move h x) :=
  (Affine.Point.map_map (W':=model F) h.toAlgHom g.toAlgHom x).symm

end Curve
end BUFM.Dwork.Binary.Elliptic

end
end
