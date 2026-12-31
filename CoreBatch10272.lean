import CoreBatch10255
import CoreBatch10261
import CoreBatch10156
import CoreBatch10177
import CoreBatch10174
import CoreBatch00198
import CoreBatch00293
import CoreBatch00259
import CoreBatch00744
import CoreBatch00256
import CoreBatch00257
import CoreBatch10004
import BUFM.FrobDescent
import CoreBatch00308
import CoreBatch00195
import CoreBatch00134
import CoreBatch00122
import CoreBatch00303
import CoreBatch00154


-- Positive.TateNormalization
section



/-! # Two integral choices of the global Galois twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Isobaric
namespace AtCoefficient
variable {p n : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {D : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D.D} {x : GK K}
namespace Tate

inductive Formula (κ : ℤ_[p] →+* D.D) (n : ℕ) (χ : GK K →* D.Dˣ)
    (M : Subgroup (GK K)) (δ : M → D.Dˣ) : Prop
  | odd (hp : p ≠ 2) (s : PrincipalRoot (quotient K κ n)) (he : χ = s.r)
      (hm : ∀ g : M, δ g = finitePart K κ n g.val)
  | dyadic (hp : p = 2) (m : ℕ) (hn : n = 2*m+1) (he : χ = cyclicPower K κ (-(m:ℤ)))
      (hm : ∀ g : M, δ g = 1)

variable {M : Subgroup (GK K)} {δ : M → D.Dˣ} {χ : GK K →* D.Dˣ}

omit [NumberField K] in
theorem Formula.adic (h : Formula κ n χ M δ) : IntegralChar χ := by
  cases h with
  | odd hp s he _ => rw [he]; exact root_integral hp s
  | dyadic _ _ _ he _ => rw [he]; exact cyclic_lc κ _

omit [NumberField K] in
theorem Formula.kernel (h : Formula κ n χ M δ) {x : GK K} (hx : epsilon K p x = 1) :
    cyc K κ x = 1 ∧ χ x = 1 := by
  have he : cyc K κ x = 1 := by rw [cyc,MonoidHom.comp_apply,hx,map_one]
  refine ⟨he,?_⟩
  cases h with
  | odd hp s eq _ =>
    rw [eq]
    have ht : teich K κ x = 1 := tameCharacter.trivial _ _ (by
      rw [digitChar,MonoidHom.comp_apply,he,map_one])
    exact s.kernel (odd_residue_two _ hp) (by rw [quotient_value,he,ht,div_one,one_zpow])
  | dyadic _ m _ eq _ =>
    rw [eq,value,he,one_zpow]

theorem Formula.outside (h : Formula κ n χ M δ) {v : Place K} (hv : Primes.below v ≠ p) :
    Primes.Unramified (cyc K κ) v ∧ Primes.Unramified χ v :=
  ⟨fun _ hw _ hg ↦ (h.kernel (inertia_law hw (below_ne.mp hv) hg)).1,
    fun _ hw _ hg ↦ (h.kernel (inertia_law hw (below_ne.mp hv) hg)).2⟩

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TateAvatar
section




/-! # The two normalizations after embedding in the field of Hecke eigenvalues -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Isobaric
namespace AtCoefficient
variable {p n : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {D : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D.D} {x : GK K}
namespace Tate

open Polar Primes.Marking.Ambient.Projection
variable {ι Z R F : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {χ : Z →* D.Dˣ} {ξ : GK K →* D.Dˣ} [Field F] [Algebra D.D F]

abbrev pass (F : Type u) [Field F] [Algebra D.D F] (s : GK K →* D.Dˣ) :=
  (Units.map (algebraMap D.D F).toMonoidHom).comp s

abbrev Normalization (κ : ℤ_[p] →+* D.D) (ρ : GK K →* Point d ν)
    (χ : Z →* D.Dˣ) (ξ : GK K →* D.Dˣ) :=
  Formula κ (Fintype.card ι) ξ (cmGroup ρ) (fun g ↦ χ (ρ g.val).tag)

omit [NumberField K] in
theorem normalization (h : Normalization κ ρ χ ξ) :
    Twisting ρ χ (pass F (cyc K κ)) (pass F ξ) := by
  let i := Units.map (algebraMap D.D F).toMonoidHom
  cases h with
  | odd hp s he hm =>
    refine Or.inl ⟨pass F (teich K κ),fun g ↦ ?_,fun g ↦ ?_⟩
    · change i (ξ g) ^ 2 = (i (cyc K κ g) / i (teich K κ g)) ^ ((Fintype.card ι:ℤ)-1)
      rw [← map_pow,he,s.square,quotient_value,map_zpow,_root_.map_div]
    change (i (χ (ρ g.val).tag)).val = (i (teich K κ g.val) ^ ((1:ℤ)-Fintype.card ι)).val
    rw [hm,← map_zpow]
    rfl
  | dyadic hp m hn he hm =>
    refine Or.inr ⟨m,hn,fun g ↦ ?_,fun g ↦ ?_⟩
    · change i (ξ g) = i (cyc K κ g) ^ m
      rw [he,value,neg_neg,zpow_natCast,map_pow]
    change (i (χ (ρ g.val).tag)).val = 1
    rw [hm,map_one,Units.val_one]

theorem cyclotomic_frob (z : Frobenius K) (hv : Primes.below z.v ≠ p) {w : Fˣ}
    (he : w.val^2 = (Primes.norm z.v : F)) :
    pass F (cyc K κ) z.φ⁻¹ = (w^2)⁻¹ := by
  rw [map_inv]
  apply congrArg Inv.inv
  apply Units.ext
  change algebraMap D.D F (κ (epsilon K p z.φ).val) = (w^2).val
  rw [frobenius_law K p z hv,map_natCast,map_natCast,Units.val_pow_eq_pow_val,he]

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TateContinuity
section


/-! # Continuity of both avatars and simultaneous ramification control -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Isobaric
namespace AtCoefficient
variable {p n : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {D : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D.D} {x : GK K}
namespace Tate

open Polar Primes.Marking.Ambient.Projection
variable {ι Z R F : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {χ : Z →* D.Dˣ} {ξ : GK K →* D.Dˣ} [Field F] [Algebra D.D F]

variable {S T : Set (Place K)} {θ : GK K →* D.Dˣ}

omit [NumberField K] [Fact p.Prime] in
theorem pass_unramified {v : Place K} (h : Primes.Unramified θ v) :
    Primes.Unramified (pass F θ) v := by
  intro w hw g hg
  rw [pass,MonoidHom.comp_apply,h w hw g hg,map_one]

theorem clean (h : Normalization κ ρ χ ξ) (hp : ContainsP S p) (hs : S ⊆ T) :
    ∀ v ∉ T, Primes.Unramified (pass F (cyc K κ)) v ∧ Primes.Unramified (pass F ξ) v := by
  intro v hv
  obtain ⟨a,b⟩ := h.outside (below_ne.mpr (fun ha ↦ hv (hs (hp v ha))))
  exact ⟨pass_unramified a,pass_unramified b⟩

variable [TopologicalSpace D.D] [CompactSpace D.D] [T2Space D.D] [IsTopologicalRing D.D]
    [TopologicalSpace F]

omit [NumberField K] [Fact p.Prime] in
theorem pass_continuous (hi : Continuous (algebraMap D.D F)) (h : IntegralChar θ) :
    Continuous (values (pass F θ)) := by
  apply hi.comp (f := fun g ↦ (θ g).val)
  apply continuity_of_precision (Scaling.cofinal D.D)
  exact fun n ↦ (h n).comp Units.val

omit [NumberField K] in
theorem both (hi : Continuous (algebraMap D.D F)) (h : Normalization κ ρ χ ξ) :
    Continuous (values (pass F (cyc K κ))) ∧ Continuous (values (pass F ξ)) :=
  ⟨pass_continuous hi (integral K κ),pass_continuous hi h.adic⟩

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ComplexRoots
section




/-! # A common choice of positive square roots in the Satake normalization -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

namespace ComplexRoots
variable (j : ℂ →+* F) (v : Place K)

def root : Fˣ :=
  Units.mk0 (j ((Real.sqrt (Primes.norm v) : ℝ) : ℂ)) (by
    have h := Completions.positive_norm v
    have hn : 0 < (Primes.norm v : ℝ) := by exact_mod_cast (by omega : 0 < Primes.norm v)
    apply (map_ne_zero j).mpr
    exact_mod_cast (Real.sqrt_pos.2 hn).ne')

omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem square : (root j v).val ^ 2 = (Primes.norm v : F) := by
  change j ((Real.sqrt (Primes.norm v) : ℝ) : ℂ)^2 = _
  rw [← map_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast,map_natCast]
end ComplexRoots

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspidalParameters
section


/-! # Complex cuspidal parameters and the arithmetic normalization at good places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

structure CuspidalParameters (ι K : Type u) [Field K] where
  angular : AngularData K
  ranks : Ranks ι
  uniformizer : Frobenius K → angular.I
  roots : Frobenius K → ∀ i, Fin (ranks.a i) → ℂ

namespace CuspidalParameters
variable (B : CuspidalParameters ι K) (ρ : GK K →* Point d ν)
    (j : ℂ ≃+* F) (κ : ℤ_[p] →+* D₀.D) (hv : ContainsP V₀ p)

def places (hv : ContainsP V₀ p) : DiscretePlaces ρ V₀ (Tate.pass F (Tate.cyc K κ)) where
  D := B.angular
  ranks := B.ranks
  comparison := j.toRingHom
  uniformizer := B.uniformizer
  w z := ComplexRoots.root j.toRingHom z.v
  rootsAt z i k := j (B.roots z i k)
  square z := ComplexRoots.square _ z.v
  reciprocal z hz := Tate.cyclotomic_frob z (below_ne.mpr fun h ↦ hz (hv _ h))
    (ComplexRoots.square _ _)

def strings (z : Frobenius K) := orderedRoots B.ranks.e (ComplexRoots.root j.toRingHom z.v)
  (fun i k ↦ j (B.roots z i k))

def values (z : Frobenius K) := Chamber.labels (ComplexRoots.root j.toRingHom z.v) (B.strings j z)

end CuspidalParameters

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CommonTransfer
section


/-! # Construction of the direct sum with a prescribed global normalization -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

structure Transfer (L : Catalogue S T) (ρ : GK K →* Point d ν)
    (κ : ℤ_[p] →+* D₀.D) (hv : ContainsP V₀ p) (j : ℂ ≃+* F) where
  complex : CuspidalParameters ι K
  inputs : (complex.places ρ j κ hv).CuspidalInputs L
  /-- Retain the particular Galois realizations chosen for comparison at the
  ramified places. The existence of other choices is used for avoidance. -/
  system : (complex.places ρ j κ hv).System L

namespace Transfer
variable {hv : ContainsP V₀ p} (B : Transfer L ρ κ hv j)

def rep (θ : GK K →* D₀.Dˣ) := B.system.rep (Tate.pass F θ) 1

variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D]
    (hi : Continuous (algebraMap D₀.D F)) (h : Tate.Normalization κ ρ ψ θ)

def source (hi : Continuous (algebraMap D₀.D F)) (h : Tate.Normalization κ ρ ψ θ) :
    DiscreteSource L ψ V₀ (B.rep θ) where
  ε := Tate.pass F (Tate.cyc K κ)
  ξ := Tate.pass F θ
  he := (Tate.both hi h).1
  hx := (Tate.both hi h).2
  hu := Tate.clean h hv (Set.Subset.refl _)
  twisting := Tate.normalization h
  places := B.complex.places ρ j κ hv
  inputs := B.inputs
  system := B.system
  U := 1
  realized := rfl

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TransferSplit
section


/-! # Recovering the split comparison on the same spherical models -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

namespace Transfer
variable {hv : ContainsP V₀ p} (B : Transfer L ρ κ hv j)
    [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D]
    (hi : Continuous (algebraMap D₀.D F)) (h : Tate.Normalization κ ρ ψ θ)
    {A₁ : Type u} {P₁ : Adeles.Level A₁ Y} {G₁ : ℕ → Translates A₁}
    {s₁ : Set (Y → F)} {z : Frobenius K} {g : cmGroup ρ}

def LocalModel (z : Frobenius K) (P₁ : Adeles.Level A₁ Y) (G₁ : ℕ → Translates A₁)
    (s₁ : Set (Y → F)) : Prop :=
  Nonempty (SphericalModel P₁ G₁ s₁ (ComplexRoots.root j.toRingHom z.v)
    (B.complex.strings j z) (Primes.norm z.v))

omit [IsTopologicalRing F]

theorem split (hφ : z.φ⁻¹ = g.val) (hs : B.LocalModel z P₁ G₁ s₁) :
    (B.source hi h).Split z g (algebraMap D₀.D F (θ z.φ⁻¹).val) P₁ G₁ s₁ := by
  refine ⟨?_,hs⟩
  rw [hφ]
  rfl

theorem labels (z : Frobenius K) :
    (B.source hi h).labelsAt z = B.complex.values j z := rfl

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SphericalComponent
section



/-! # Unramified comparison at the level of one local constituent -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}
namespace Transfer
variable {hv : ContainsP V₀ p} (B : Transfer L ρ κ hv j)
    {A₁ : Type u} {P₁ : Adeles.Level A₁ Y} {G₁ : ℕ → Translates A₁}
    {z : Frobenius K} {T₀ : CompactPoints A₁} {U : Subgroup T₀.H}
    {E : Submodule F (A₁ → F)} {a : T₀.AutomorphicPart E}

def Unramified (z : Frobenius K) (U : Subgroup T₀.H)
    (G₁ : ℕ → Translates A₁) (a : T₀.AutomorphicPart E) : Prop :=
  ∃ S₁ : SphericalSite T₀ ι (Primes.norm z.v) G₁, S₁.standard U ∧
    S₁.realizes a (ComplexRoots.root j.toRingHom z.v) (B.complex.strings j z)

variable {B} [CharZero F]

omit [IsTopologicalRing F] in
theorem Unramified.model (h : B.Unramified z U G₁ a) (hl : T₀.At P₁ U)
    (hn : E.comap (pull F P₁.π) ≠ ⊥) :
    B.LocalModel z P₁ G₁ (E.comap (pull F P₁.π)) := by
  obtain ⟨_,hu,hS⟩ := h
  exact hS.model j hu hl hn

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.BorelAtCompletions
section







/-! # Borel induction at the two choices of local uniformizer -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

/-- For the upper Borel with normalized induction, retain the existence of
a principal series embedding when the Jacquet quotient is nonzero and the
geometric lemma for the two Borel subgroups. -/
def BorelResults (t : PanelTopology P) (d : P.Valuation) (w : Fˣ) : Prop :=
  letI := t.top
  letI := t.ring
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
    (D : Panel.Frame P ι n), D.PrincipalCriterion d w.ne_zero ∧ D.GeometricalLemma d w.ne_zero

/-- Bernstein and Zelevinsky (1977), §§2.3, 2.5, 2.12 and 2.13,
specialized to the finite completions used in the definite construction. -/
def BZ : Prop :=
  ∀ {K F : Type u} [Field K] [NumberField K] [Field F] (j : ℂ ≃+* F) (v : Place K),
    BorelResults (placeTopology v) (panelVal v) (ComplexRoots.root j.toRingHom v) ∧
    ∀ u, BorelResults ((placeTopology v).scale u) (scaleVal (panelVal v) u)
      (ComplexRoots.root j.toRingHom v)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.StandardBorelData
section





/-! # Realization of the compact model in normalized upper Borel induction -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}
variable [Fintype J] [DecidableEq J] {D : Characters P L} {G : Type u} [CommGroup G]

open PositiveBG PositiveBG.OrdinaryGroup PositiveBG.PlaceRing Filter Topology
variable {k : J}
set_option maxHeartbeats 3000000

open Primes
variable {F : Type u} [Field F] {Z : MarkedSet p J}
    [Fact p.Prime] {A : ResidueMaps Z P L}
set_option synthInstance.maxHeartbeats 242000

structure AtResidue (A : ResidueMaps Z P L) (k : J) (F : Type u) [Field F] where
  t : PanelTopology (L k)
  d : (L k).Valuation
  factors : Local.Factors (L k)
  x : (L k).Oˣ
  value : (L k).residueUnits x = A.unit k
  w : Fˣ
  sq : w.val^2 = (P.q k : F)
  bz : BorelResults t d w

namespace AtResidue
variable (D : AtResidue A k F) (ι : Type u) [LinearOrder ι] [Fintype ι]

def frame : Frame (L k) ι (Fintype.card ι) :=
  UpperPoints.frame D.factors (Fintype.orderIsoFinOfCardEq ι rfl).symm D.x

variable [Nonempty ι]

def model :
    letI := D.t.top
    letI := D.t.ring
    BorelModel (A.chars.levels ι) k (D.frame ι) D.w.val :=
  letI := D.t.top
  letI := D.t.ring
  { ord := D.d
    openUnits := D.t.unit_open D.d
    compact := D.t.compact_gl ι
    compactN := D.t.upper_compact ι
    openLevel := open_local_level A.chars k D.t ι
    iwasawa := Isobaric.Chamber.iwasawa D.d ι
    square := D.sq
    ne := D.w.ne_zero
    geometric := (D.bz ι (D.frame ι)).2 }

end AtResidue

end BUFM.Control.Panel

end
end


-- Positive.ChosenReciprocityUnit
section



/-! # The inertial class of the chosen residue generator for the two finite levels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Control.Panel Iwahori.Alcove
namespace ReciprocitySystem
variable (A : ReciprocitySystem.{u}) {z : Frobenius K} (b : Primes.Pair z)

def liftUnit : (panel z.v).Oˣ :=
  unitsCopy z.v ((A.atFrob z).δ ⟨b.τ,b.inert⟩)

theorem unit_reduction (v : Place K) (x : (O v)ˣ) :
    (panel v).residueUnits (unitsCopy v x) = residueUnits v x := by
  apply Units.ext
  exact congrArg (IsLocalRing.residue (O v)) ((panelCopy v).symm_apply_apply x.val)

theorem matched_unit : (panel z.v).residueUnits (A.liftUnit b) = A.normalizedAt z b b.tau := by
  rw [liftUnit,unit_reduction]
  exact (A.restriction z b ⟨b.τ,b.inert⟩).symm

variable {J R₀ : Type u} [CommRing R₀] {p m : ℕ}
    (Z : MarkedSet p J) [NumberField Z.K] (S : Parameters J R₀ p m)
    (hq : ∀ k, S.q k = Primes.norm (Z.z k).v)

theorem at_old (k : J) :
    (panels Z k).residueUnits (A.liftUnit (Z.b k)) = (A.finiteMaps Z S hq).unit k :=
  A.matched_unit _

theorem at_marked (u : ∀ k, (panels Z k).Oˣ) (k : J) :
    (withUnit (panels Z k) (u k)).residueUnits (A.liftUnit (Z.b k)) =
      (scaleMaps (A.finiteMaps Z S hq) u).unit k :=
  A.matched_unit _

end ReciprocitySystem

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.LocalWeilGroup
section



/-! # The Weil subgroup generated by inertia and one arithmetic Frobenius -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Reduction
namespace LocalWeil
variable {z : Frobenius K} (b : Primes.Pair z)

def group (z : Frobenius K) : Subgroup (GK K) :=
  inertia z.w ⊔ Subgroup.zpowers z.φ

omit [NumberField K] in
theorem contains (z : Frobenius K) : inertia z.w ≤ group z := le_sup_left

theorem inside (z : Frobenius K) : group z ≤ decomp z.w :=
  sup_le (inertia_le _) (Subgroup.zpowers_le.mpr (frob_decomp z.frob))

def frob (z : Frobenius K) : group z :=
  ⟨z.φ,show z.φ ∈ group z from
    (show Subgroup.zpowers z.φ ≤ group z from le_sup_right) (Subgroup.mem_zpowers _)⟩

def incl (z : Frobenius K) : inertia z.w →* group z :=
  Subgroup.inclusion (contains z)

def difference : inertia z.w := ⟨_,b.diff⟩

def generator : inertia z.w := ⟨_,b.inert⟩

def lifted : group z := incl z (difference b) * frob z

omit [NumberField K] in
theorem at_lift : (lifted b).val = b.σ := mul_inv_cancel_right _ _

def atInertia : group z := incl z (generator b)

omit [NumberField K] in
theorem at_inertia : (atInertia b).val = b.τ := rfl

omit [NumberField K] in
theorem lifted_iff {M : Subgroup (GK K)} (hi : inertia z.w ≤ M) (hf : z.φ ∈ M) :
    group z ≤ M := sup_le hi (Subgroup.zpowers_le.mpr hf)

end LocalWeil

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.NormalizedArtin
section


/-! # The two normalizations of the inverse Artin map on the Weil subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Reduction
namespace LocalWeil
variable {z : Frobenius K} (b : Primes.Pair z)

variable {A : ReciprocitySystem.{u}}

/-- Inverse Artin with the geometric normalization, restricted to the
Weil group of a specified prolongation. -/
structure ArtinMap (A : ReciprocitySystem.{u}) (z : Frobenius K) where
  toUnits : group z →* (panel z.v).Fˣ
  valuation : (panelVal z.v).order (toUnits (frob z)) = -1
  restriction : ∀ x, toUnits (incl z x) =
    (panel z.v).unitEmbed (unitsCopy z.v ((A.atFrob z).δ x))

structure Reciprocity (A : ReciprocitySystem.{u}) where
  atFrob : ∀ {K : Type u} [Field K] [NumberField K] (z : Frobenius K), ArtinMap A z

theorem unit_of_zero (d : P.Valuation) (y : P.Fˣ) (hy : d.order y = 0) :
    ∃ x, P.unitEmbed x = y := by
  have h : y.val ∈ P.O := (d.integral_iff y).mpr hy.ge
  have hi : (y⁻¹).val ∈ P.O := (d.integral_iff _).mpr (by rw [d.inverse,hy,neg_zero])
  exact ⟨⟨⟨_,h⟩,⟨_,hi⟩,Subtype.ext y.val_inv,Subtype.ext y.inv_val⟩,Units.ext rfl⟩

namespace ArtinMap
variable (D : ArtinMap A z)

theorem on_lift : (panelVal z.v).order (D.toUnits (lifted b)) = -1 := by
  rw [lifted,map_mul,D.restriction,(panelVal z.v).mul,Panel.Place.Valuation.zero_units,
    D.valuation,zero_add]

theorem on_inertia : D.toUnits (atInertia b) = (panel z.v).unitEmbed (A.liftUnit b) :=
  D.restriction _

theorem prescribed : ∃ f, D.toUnits f = (panel z.v).uniformizer⁻¹ := by
  let t := (panel z.v).uniformizer⁻¹
  obtain ⟨x,hx⟩ := unit_of_zero (panelVal z.v) (t * (D.toUnits (frob z))⁻¹) (by
    unfold t
    rw [(panelVal z.v).mul,(panelVal z.v).inverse,(panelVal z.v).inverse,
      (panelVal z.v).uniformizer,D.valuation]
    decide)
  obtain ⟨u,hu⟩ := ((unitsCopy z.v).surjective.comp (A.atFrob z).quotient.surjective) x
  refine ⟨incl z u * frob z,?_⟩
  rw [map_mul,D.restriction,show unitsCopy z.v ((A.atFrob z).δ u) = x from hu,
    hx,inv_mul_cancel_right]

end ArtinMap

end LocalWeil

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ValuationAndUnitCoordinate
section


/-! # Projection onto the unit group using an element of order minus one -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

def toField (v : Place K) : (O v)ˣ →* (panel v).Fˣ :=
  (panel v).unitEmbed.comp (unitsCopy v).toMonoidHom

theorem faithful (v : Place K) : Function.Injective (toField v) := by
  intro x y h
  apply (unitsCopy v).injective
  exact Units.ext (Subtype.ext (congrArg Units.val h))

theorem order_units (x : (O v)ˣ) : (panelVal v).order (toField v x) = 0 :=
  (panelVal v).zero_units _

theorem unit_exists (x : (panel v).Fˣ) (h : (panelVal v).order x = 0) :
    ∃ u : (O v)ˣ, toField v u = x := by
  obtain ⟨y,hy⟩ := unit_of_zero (panelVal v) x h
  obtain ⟨u,rfl⟩ := (unitsCopy v).surjective y
  exact ⟨u,hy⟩

variable {a : (panel v).Fˣ} (ha : (panelVal v).order a = -1)

include ha in
theorem minus_power (m : ℤ) : (panelVal v).order (a^m) = -m := by
  let d := panelVal v
  have he (n : ℕ) : d.order (a^n) = -(n:ℤ) := by
    induction n with
    | zero => rw [pow_zero,d.toDiscrete.one,Nat.cast_zero,neg_zero]
    | succ n ih =>
      rw [pow_succ,d.mul,ih,show d.order a = -1 from ha,Nat.cast_succ]
      omega
  change d.order _ = _
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,he]
  | negSucc n => rw [zpow_negSucc,d.inverse,he]; omega

include ha in
theorem represents (x : (panel v).Fˣ) :
    ∃ u : (O v)ˣ, toField v u = x * a ^ (panelVal v).order x := by
  apply unit_exists
  rw [(panelVal v).mul,minus_power ha,add_neg_cancel]

def angular : (panel v).Fˣ →* (O v)ˣ where
  toFun x := (represents ha x).choose
  map_one' := faithful v <| by rw [(represents ha 1).choose_spec,(panelVal v).toDiscrete.one,
    zpow_zero,mul_one,map_one]
  map_mul' x y := faithful v <| by
    rw [map_mul,(represents ha _).choose_spec,(represents ha _).choose_spec,
      (represents ha _).choose_spec,(panelVal v).mul,zpow_add]
    ac_rfl

theorem kill : angular ha a = 1 := by
  apply faithful v
  change toField v (represents ha a).choose = _
  rw [(represents ha a).choose_spec,ha,zpow_neg_one,mul_inv_cancel,map_one]

theorem left (x : (O v)ˣ) : angular ha (toField v x) = x := by
  apply faithful v
  exact (represents ha _).choose_spec.trans (by rw [order_units,zpow_zero,mul_one])

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ProfiniteLocalSymbol
section




/-! # The direct local symbol and its profinite completion property -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

abbrev ab (w : RootIdeal K) := TopologicalAbelianization (decomp w)

abbrev proj (w : RootIdeal K) := NormSymbol.projection (decomp w)

def onInertia (w : RootIdeal K) := (proj w).comp (AtCoefficient.incl w)

omit [NumberField K] in
theorem separated (w : RootIdeal K) : T2Space (ab w) := by
  haveI := Subgroup.isClosed_topologicalClosure (commutator (decomp w))
  exact inferInstanceAs (T2Space (decomp w ⧸ (commutator (decomp w)).topologicalClosure))

/-- Local class field theory with the geometric normalization.
Finite abelian quotients are tested on the multiplicative group.
Openness of their kernel is tested on the open unit subgroup. -/
structure Symbol (v : Place K) (w : RootIdeal K) where
  recMap : (panel v).Fˣ →* ab w
  continuous : Continuous (recMap.comp (toField v))
  units : (recMap.comp (toField v)).range = (onInertia w).range
  uniformizer : ∀ g : decomp w, IsFrobenius w v g.val →
    recMap (panel v).uniformizer * proj w g ∈ (onInertia w).range
  completion : ∀ {H : Type u} [CommGroup H] [Finite H] (χ : (panel v).Fˣ →* H),
    IsLocallyConstant (χ.comp (toField v)) →
    ∃ f : ab w →* H, IsLocallyConstant f ∧ f.comp recMap = χ

namespace Symbol
variable (A : Symbol v w)
theorem finite_tests {x : (panel v).Fˣ} (hx : A.recMap x = 1)
    (χ : (panel v).Fˣ →* G) (hc : IsLocallyConstant (χ.comp (toField v))) :
    χ x = 1 := by
  obtain ⟨f,_,hf⟩ := A.completion χ hc
  rw [← hf,MonoidHom.comp_apply,hx,map_one]

theorem extend_character {a : (panel v).Fˣ} (ha : (panelVal v).order a = -1)
    (f : (O v)ˣ →* G) (hf : IsLocallyConstant f) :
    ∃ g : ab w →* G, IsLocallyConstant g ∧ g (A.recMap a) = 1 ∧
      ∀ u : (O v)ˣ, g (A.recMap (toField v u)) = f u := by
  have he : (f.comp (angular ha)).comp (toField v) = f := by
    ext u
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,left]
  obtain ⟨g,hg,ht⟩ := A.completion (f.comp (angular ha)) (he.symm ▸ hf)
  have hm (x) : g (A.recMap x) = f (angular ha x) := DFunLike.congr_fun ht x
  exact ⟨g,hg,by rw [hm,kill,map_one],fun u ↦ by rw [hm,left]⟩

end Symbol

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.LocalIntegralAlgebra
section







/-! # Integral domains over complete local rings and the place cut out by their maximal ideals -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

theorem integral_local (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra R A] [Algebra.IsIntegral R A] : IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  let B := Algebra.adjoin R ({a} : Set A)
  have hfin : Module.Finite R B :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  obtain ⟨hlocal,_⟩ := Patch.CompleteAlgebra.complete_finite (algebraMap R B)
    (FiniteDVR.finite_map hfin)
  let b : B := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  rcases isUnit_or_isUnit_one_sub_self b with h|h
  · exact .inl (h.map B.val)
  · right
    simpa only [map_sub, map_one] using h.map B.val

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
abbrev Ω (v : Place K) := Coefficient.Closure (O v)
abbrev D (v : Place K) := integralClosure (O v) (Ω v)

scoped instance (v : Place K) : IsLocalRing (D v) :=
  integral_local (O v) (D v)

theorem under (v : Place K) :
    (maximalIdeal (D v)).comap (algebraMap (O v) (D v)) = maximalIdeal (O v) :=
  eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end
