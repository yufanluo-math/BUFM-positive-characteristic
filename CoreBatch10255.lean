import CoreBatch10250
import CoreBatch00737
import CoreBatch00209
import CoreBatch00739
import CoreBatch00201
import CoreBatch00743
import CoreBatch00200
import CoreBatch00198


-- Positive.SelectedLocalFlags
section



/-! # Producing the marked local data from the two soluble extensions -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
include E in
theorem flags (B : AtCoefficient.LocalLaws.{u}) (hf : SinglePrime.FullInertia F p)
    (hk : Function.Injective κ)
    (ho : ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn κ s.r w H₀)
    (hu : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup)
    {j : ℕ} (d : Outcome a.B U₀ a.d p a.threshold
      (Requirements.copies (D.JAny × Fin n) O) j b l R)
    (r : RootList p l (Rows (D.JAny × Fin n) O) s.R.D) :
    Nonempty (e.LocalData H b l) := by
  obtain ⟨P,o,h⟩ := AtCoefficient.sites B d.toSpecification (W₀.tower R) hf hk
    (X := X₁) (fun i ↦ e.restriction H i) (e.orders H ho hu d.small)
  exact ⟨⟨⟨d.large,d.copies⟩,r,P,d.toSpecification.congruence E X₁,o,h⟩⟩

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ChooseFramed
section



/-! # The selected field supplies the ordered frames and genuine inertia representatives -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
include E in
theorem framed (B : AtCoefficient.LocalLaws.{u}) (hf : SinglePrime.FullInertia F p)
    (hk : Function.Injective κ)
    (ho : ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn κ s.r w H₀)
    (hu : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup)
    {j : ℕ} (d : Outcome a.B U₀ a.d p a.threshold
      (Requirements.copies (D.JAny × Fin n) O) j b l R)
    (r : RootList p l (Rows (D.JAny × Fin n) O) s.R.D) :
    ∃ w : e.LocalData H b l, Nonempty (w.FramesAt κ) := by
  obtain ⟨P,o,h,hf⟩ := AtCoefficient.framed_sites B E d.toSpecification (W₀.tower R) hf hk
    (X := X₁) (fun i ↦ e.restriction H i) (e.orders H ho hu d.small)
  refine ⟨⟨⟨d.large,d.copies⟩,r,P,d.toSpecification.congruence E X₁,o,h⟩,?_⟩
  exact ⟨fun i ↦ (hf i).some⟩

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SymplecticTwist
section




/-! # The Teichmüller multiplier of a symplectic lift is trivial on the cyclotomic kernel -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

open PairedModel Isobaric
variable {L : Type u} [Field L] [NumberField L] [Algebra L K]
    {B : Type u} [CommRing B] [IsLocalRing B] [Finite (ResidueField B)]
    {Z : Type u} [Group Z] {η : Z →* Bˣ} {a : GK L →* Z}
    {m : ℤ} {f : ResidueField B →+* ResidueField V.D}

omit [NumberField L] in
theorem kernel_tame
    (h : ∀ x, residue V.D (cyclicPower L κ m x).val = f (residue B (η (a x)).val))
    (x : GK L) (hx : x ∈ (epsilon L p).ker) : seedFactor f η a x = 1 := by
  apply tameCharacter.trivial
  apply Units.ext
  apply f.injective
  change f (residue B (η (a x)).val) = f 1
  rw [← h,cyclic_kernel hx,Units.val_one,map_one,map_one]

theorem odd_correct (hp : p ≠ 2) (Q : FieldView L K)
    (hl : IsLocallyConstant (reducedFactor η a))
    (h : ∀ x, residue V.D (cyclicPower L κ m x).val = f (residue B (η (a x)).val)) :
    ∃ t : PrincipalRoot (seedFactor f η a / cyclicPower L κ m), Suitable κ (t.r.comp Q.emb) := by
  obtain ⟨t⟩ := principal_correction (odd_residue_two _ hp) h
  exact ⟨t,odd_restriction Q hp (tame_lc f hl) (kernel_tame h) t⟩

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OddNormalized
section



/-! # The odd rank-doubling construction with the integral CM polarization and ordinary flags -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Correction SinglePlace Primes PairedModel Isobaric AtCoefficient
variable {G : Type u} [Group G] {K L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra L K] {p : ℕ} [Fact p.Prime]
    {ι ω D : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [CommRing D] [IsLocalRing D] [Finite (ResidueField D)]
    {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {τ : G ≃* G} {Λ : G →* Matrix ι ι D} {η : G →* Dˣ}
    {f : ResidueField D →+* ResidueField V.D} {a : GK L →* G}
    {σ : GK K →* GK K} {x : GK L} {m : ℤ}
    {w : GK L →* GL (Rows ι ω) V.D} {A : GL (Rows ι ω) V.D}

theorem SymplecticLift.normalized (hp : p ≠ 2) (Q : FieldView L K)
    (d : SymplecticLift Λ τ η f a x w A (cyclicPower L κ m))
    (hx : x*x = 1) (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y)
    (hl : IsLocallyConstant (reducedFactor η a))
    (h₀ : letI := matrixOrder (Rows ι ω)
          SeedConditions κ (w.comp Q.emb)) :
    letI := matrixOrder (Rows ι ω)
    ∃ t : PrincipalRoot (seedFactor f η a / cyclicPower L κ m),
      OriginLattice Λ τ η f (a.comp Q.emb) σ
        ((twist w t.r).comp Q.emb) (w x * A) ∧
      SeedConditions κ ((twist w t.r).comp Q.emb) := by
  letI := matrixOrder (Rows ι ω)
  obtain ⟨t,ht⟩ := odd_correct hp Q hl d.multiplier
  exact ⟨t,d.lattice hx hs t,h₀.twist_by ht⟩

end BUFM.PositiveBG

end
end


-- Positive.LiftMultiplier
section



/-! # Signs and coefficient comparison for the odd symplectic multiplier -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open AtCoefficient Primes
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] {p n : ℕ} [Fact p.Prime] {D : Type u} [CommRing D]
    [IsLocalRing D] [CharP D p] {V : Curves.Valuation.{u} p}
    (κ : ℤ_[p] →+* V.D) (f : ResidueField D →+* ResidueField V.D)
    {x : GK L} {φ : L →+* ℂ}

omit [NumberField L] in
theorem cyclic_power_value (x : GK L) :
    cyclicPower L κ ((n:ℤ)-1) x =
    (Units.map κ.toMonoidHom (epsilon L p x)) ^ ((1:ℤ)-n) := by
  change (Units.map κ.toMonoidHom (epsilon L p x)⁻¹) ^ ((n:ℤ)-1) = _
  rw [map_inv,inv_zpow,← zpow_neg,neg_sub]

theorem cyclic_power_sign (hn : Even n) (hc : RealLift φ x) :
    cyclicPower L κ ((n:ℤ)-1) x = -1 := by
  have ht : Units.map κ.toMonoidHom (epsilon L p x) = -1 := by
    apply Units.ext
    change κ (epsilon L p x).val = -1
    rw [hc.cyclo p,map_neg,map_one]
  rw [cyclic_power_value,ht,odd_signed_power hn]

omit [NumberField F] in
theorem compare_digit (x : GK F) :
    Units.map (residue V.D).toMonoidHom (Units.map κ.toMonoidHom (epsilon F p x)) =
    Units.map f.toMonoidHom (Units.map (residue D).toMonoidHom
      (Units.map (ZMod.castHom (show p ∣ p^1 by simp) D).toMonoidHom (digit F p x))) := by
  let t := ZMod.castHom (show p ∣ p^1 by simp) D
  have he : ringChar (ResidueField V.D) ∣ p^1 := by rw [ringChar.eq _ p,pow_one]
  exact Units.ext (Coefficient.finite_scalar he ((residue V.D).comp κ)
    (f.comp ((residue D).comp (t.comp (PadicInt.toZModPow 1)))) (epsilon F p x).val)

end BUFM.PositiveBG

end
end


-- Positive.ReducedMultiplier
section


/-! # Agreement with the residual multiplier after restriction to the totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open AtCoefficient Primes
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] {p n : ℕ} [Fact p.Prime] {D : Type u} [CommRing D]
    [IsLocalRing D] [CharP D p] {V : Curves.Valuation.{u} p}
    (κ : ℤ_[p] →+* V.D) (f : ResidueField D →+* ResidueField V.D)
    {x : GK L} {φ : L →+* ℂ}

theorem compare_cyclic (n : ℕ) (J : FieldView F L) (x : GK L) :
    residue V.D (cyclicPower L κ ((n:ℤ)-1) x).val =
      f (residue D (oddChar p n D J.emb x).val) := by
  have he := compare_digit κ f (J.emb x)
  rw [J.cyclotomic] at he
  let q := ZMod.castHom (show p ∣ p^1 by simp) D
  rw [cyclic_power_value]
  change (Units.map (residue V.D).toMonoidHom
      ((Units.map κ.toMonoidHom (epsilon L p x)) ^ ((1:ℤ)-n))).val =
    (Units.map f.toMonoidHom (Units.map (residue D).toMonoidHom
      ((Units.map q.toMonoidHom (digit F p (J.emb x))) ^ ((1:ℤ)-n)))).val
  rw [map_zpow,map_zpow,map_zpow,he]

end BUFM.PositiveBG

end
end


-- Positive.OddComparison
section


/-! # The exact symplectic comparison at the first totally real field -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

abbrev doubles (V : FieldView F U.K) := Rows ((full V p).JAny × Fin n) PEmpty.{u+1}
abbrev oddPower (V : FieldView F U.K) (L : Type u) [Field L] (κ : ℤ_[p] →+* R.D) :=
  cyclicPower L κ ((oddRankAny V : ℤ)-1)

structure OddComparison (P : IsolatingPrime U V) (c : GK F) (W : FieldView F L)
    (f : ResidueField U.D.D →+* ResidueField R.D) (κ : ℤ_[p] →+* R.D)
    (w : GK L →* GL (doubles V) R.D) (J : GL (doubles V) R.D) : Prop where
  eqn : Equation id w J (oddPower V L κ)
  skew : J.valᵀ = -J.val
  reduction : ∀ g, (residue R.D).mapMatrix (w g).val = f.mapMatrix (rationalBar P c (W.emb g)).val
  form : (residue R.D).mapMatrix J.val = f.mapMatrix (rationalForm P c).val

variable {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

theorem OddComparison.lift (h : OddComparison P c W f κ w J) (hc : RealLift ψ x)
    (hx : W.emb x = c) :
    SymplecticLift ((full V p).modelAny P) ((full V p).conjugate c) (oddFactorAny V) f
      ((fullMap V).comp W.emb) x w J (oddPower V L κ) := by
  refine ⟨h.eqn,h.skew,cyclic_power_sign κ (doubled_card _ _) hc,
    compare_cyclic κ f (oddRankAny V) W,h.reduction,?_⟩
  rw [MonoidHom.comp_apply,hx]
  exact h.form

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OddLatticeOverCM
section


/-! # Polarized integral lattice on the initial CM field in odd characteristic -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

variable {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

theorem OddComparison.normalized (h : OddComparison P c W f κ w J) (hp : p ≠ 2)
    (hc : RealLift ψ x) (hx : W.emb x = c) (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y)
    (h₀ : letI := matrixOrder (doubles V)
          SeedConditions κ (w.comp Q.emb)) :
    letI := matrixOrder (doubles V)
    ∃ t : Isobaric.PrincipalRoot
      (seedFactor f (oddFactorAny V) ((fullMap V).comp W.emb) / oddPower V L κ),
      OriginLattice ((full V p).modelAny P) ((full V p).conjugate c) (oddFactorAny V) f
        (((fullMap V).comp W.emb).comp Q.emb) σ
        ((Dwork.Correction.twist w t.r).comp Q.emb) (w x * J) ∧
      SeedConditions κ ((Dwork.Correction.twist w t.r).comp Q.emb) := by
  letI := matrixOrder (doubles V)
  apply (h.lift hc hx).normalized hp Q hc.square hs _ h₀
  exact (odd_local (R := U.D.D) (p := p) W.continuous (oddRankAny V)).comp
    (Units.map (residue U.D.D).toMonoidHom)

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OddIsometry
section



/-! # Lifting the residual symplectic isometry without changing the Galois lattice -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

variable {w : GK L →* GL (doubles V) R.D} {J : GL (doubles V) R.D}

open Dwork.Matching

structure OddIsometry (P : IsolatingPrime U V) (c : GK F) (W : FieldView F L)
    (f : ResidueField U.D.D →+* ResidueField R.D) (κ : ℤ_[p] →+* R.D)
    (w : GK L →* GL (doubles V) R.D) (J : GL (doubles V) R.D) where
  eqn : Equation id w J (oddPower V L κ)
  skew : J.valᵀ = -J.val
  u : GL (doubles V) (ResidueField R.D)
  rep : ∀ g, (u⁻¹ * GeneralLinearGroup.map (residue R.D) (w g) * u).val =
    f.mapMatrix (rationalBar P c (W.emb g)).val
  form : u.inv * (residue R.D).mapMatrix J.val * u.invᵀ = f.mapMatrix (rationalForm P c).val

omit [NumberField L] in
theorem OddIsometry.integral (h : OddIsometry P c W f κ w J) :
    ∃ B, OddComparison P c W f κ (rebasis B w) (congruent B J) := by
  obtain ⟨B,hB⟩ := liftGL residue_surjective h.u
  refine ⟨B,h.eqn.change B,?_,?_,?_⟩
  · rw [congruent_val,transpose_mul,transpose_mul,transpose_transpose,h.skew,
      neg_mul,mul_neg,mul_assoc]
  · intro g
    change (GeneralLinearGroup.map (residue R.D) (B⁻¹ * w g * B)).val = _
    rw [map_mul,map_mul,map_inv,hB,h.rep]
  have h₁ : (residue R.D).mapMatrix B.inv = h.u.inv := by
    exact congrArg Units.inv hB
  rw [congruent_val,map_mul,map_mul,h₁]
  have h₂ : (residue R.D).mapMatrix B.invᵀ = h.u.invᵀ := congrArg Matrix.transpose h₁
  rw [h₂,h.form]

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TateCharacter
section




/-! # The cyclotomic lift and the Teichmuller factor over the real base -/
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

def cyc (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) :=
  (Units.map κ.toMonoidHom).comp (epsilon K p)

omit [NumberField K] in
theorem value {m : ℤ} (x : GK K) (κ : ℤ_[p] →+* D.D) :
    cyclicPower K κ m x = cyc K κ x ^ (-m) := by
  change (Units.map κ.toMonoidHom (epsilon K p x)⁻¹)^m = (Units.map κ.toMonoidHom (epsilon K p x))^(-m)
  rw [map_inv,inv_zpow,zpow_neg]

omit [NumberField K] in
theorem integral (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) : IntegralChar (cyc K κ) := by
  have he : cyc K κ = cyclicPower K κ (-1) :=
    MonoidHom.ext fun g ↦ by rw [value,neg_neg,zpow_one]
  rw [he]
  exact cyclic_lc κ _

def digitChar (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) :=
  (Units.map (residue D.D).toMonoidHom).comp (cyc K κ)

def teich (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) :=
  tameCharacter (RingHom.id (ResidueField D.D)) (digitChar K κ)

omit [NumberField K] in
theorem red (x : GK K) (κ : ℤ_[p] →+* D.D) :
    residue D.D (cyc K κ x).val = residue D.D (teich K κ x).val :=
  tameCharacter.scalar (RingHom.id (ResidueField D.D)) (digitChar K κ) x

omit [NumberField K] in
theorem is_lc (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) :
    IsLocallyConstant (teich K κ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (integral K κ).residue_lc g] with y hy
  exact tame_same (unit_number (RingHom.id (ResidueField D.D)))
    ((lift_tame (RingHom.id (ResidueField D.D)) (digitChar K κ)).choose_spec.1 y)
    ((lift_tame (RingHom.id (ResidueField D.D)) (digitChar K κ)).choose_spec.1 g)
    (by rw [← red,← red]; exact congrArg Units.val hy)

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TateRoot
section



/-! # The common odd-prime half power as an integral character -/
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

def finitePart (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) (n : ℕ) : GK K →* D.Dˣ where
  toFun g := teich K κ g ^ ((1:ℤ)-n)
  map_one' := by rw [map_one,one_zpow]
  map_mul' a b := by rw [map_mul,mul_zpow]

omit [NumberField K] in
theorem finite_red (x : GK K) (κ : ℤ_[p] →+* D.D) (n : ℕ) :
    residue D.D (finitePart K κ n x).val =
      residue D.D (cyclicPower K κ ((n:ℤ)-1) x).val := by
  rw [cyclic_power_value]
  let f := Units.map (residue D.D).toMonoidHom
  have he : f (cyc K κ x) = f (teich K κ x) := Units.ext (red x κ)
  change (f (teich K κ x ^ ((1:ℤ)-n))).val = (f (cyc K κ x ^ ((1:ℤ)-n))).val
  rw [map_zpow,map_zpow,he]

abbrev quotient (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) (n : ℕ) :=
  finitePart K κ n / cyclicPower K κ ((n:ℤ)-1)

omit [NumberField K] in
theorem quotient_value (x : GK K) (κ : ℤ_[p] →+* D.D) (n : ℕ) :
    quotient K κ n x = (cyc K κ x / teich K κ x) ^ ((n:ℤ)-1) := by
  change teich K κ x ^ ((1:ℤ)-n) / cyclicPower K κ ((n:ℤ)-1) x = _
  rw [value,neg_sub,← div_zpow,← neg_sub (n:ℤ) 1,zpow_neg,← inv_zpow,inv_div]

omit [NumberField K] in
theorem odd_choice (K : Type u) [Field K] (κ : ℤ_[p] →+* D.D) (n : ℕ) (hp : p ≠ 2) :
    Nonempty (PrincipalRoot (quotient K κ n)) := by
  apply principal_root (odd_residue_two _ hp)
  intro g
  let f := Units.map (residue D.D).toMonoidHom
  have he : f (finitePart K κ n g) = f (cyclicPower K κ ((n:ℤ)-1) g) :=
    Units.ext (finite_red _ _ _)
  have h : f (quotient K κ n g) = 1 := by
    rw [quotient,MonoidHom.div_apply,_root_.map_div,he,div_self']
  exact congrArg Units.val h

omit [NumberField K] in
theorem root_integral (hp : p ≠ 2) (s : PrincipalRoot (quotient K κ n)) : IntegralChar s.r := by
  have hf : IsLocallyConstant (finitePart K κ n) :=
    (is_lc K κ).comp (fun x ↦ x ^ ((1:ℤ)-n))
  exact ((integral_of_lc hf).div (cyclic_lc κ _)).root (odd_residue_two _ hp) s

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TameFactorPower
section



/-! # The lifted residual multiplier is the required power of the Teichmuller character -/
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

variable {B G : Type u} [CommRing B] [IsLocalRing B] [Finite (ResidueField B)] [Group G]
    {f : ResidueField B →+* ResidueField D.D} {η : G →* Bˣ}
    {j : GK K →* G}

omit [NumberField K] in
theorem tame_power (x : GK K)
    (h : f (residue B (η (j x)).val) = residue D.D (cyclicPower K κ ((n:ℤ)-1) x).val) :
    seedFactor f η j x = finitePart K κ n x := by
  let i := RingHom.id (ResidueField D.D)
  let r := Nat.card (ResidueField B)ˣ
  let s := Nat.card (ResidueField D.D)ˣ
  have hc : ((r*s:ℕ) : ResidueField D.D) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (unit_number f) (unit_number i)
  refine tame_same hc ?_ ?_ ?_
  · rw [pow_mul,show seedFactor f η j x ^ r = 1 from
      (lift_tame f (reducedFactor η j)).choose_spec.1 x,one_pow]
  · have he : teich K κ x ^ s = 1 := (lift_tame i (digitChar K κ)).choose_spec.1 x
    change (teich K κ x ^ ((1:ℤ)-n))^(r*s) = 1
    rw [mul_comm r,pow_mul,← zpow_natCast _ s,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      he,one_zpow,one_pow]
  rw [finite_red]
  exact (tameCharacter.scalar f (reducedFactor η j) x).symm.trans h

theorem odd_factor [CharP B p] [Algebra L K] (W : FieldView L K) (a : G →* GK L)
    (f : ResidueField B →+* ResidueField D.D) (κ : ℤ_[p] →+* D.D)
    (n : ℕ) (h : ∀ x, a (j x) = W.emb x) (x : GK K) :
    seedFactor f (oddChar p n B a) j x = finitePart K κ n x := by
  apply tame_power
  rw [compare_cyclic κ f n W]
  exact congrArg (fun g ↦ f (residue B (oddChar p n B (MonoidHom.id (GK L)) g).val)) (h x)

end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TameAt
section



/-! # The lifted residual multiplier is the required power of the Teichmuller character -/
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

variable {B G : Type u} [CommRing B] [IsLocalRing B] [Finite (ResidueField B)] [Group G]
    {f : ResidueField B →+* ResidueField D.D} {η : G →* Bˣ}
    {j : GK K →* G}

omit [NumberField K] in
theorem tame_power_at {K' : Type u} [Field K'] {j' : GK K' →* G} (z : GK K') (x : GK K)
    (h : f (residue B (η (j' z)).val) = residue D.D (cyclicPower K κ ((n:ℤ)-1) x).val) :
    seedFactor f η j' z = finitePart K κ n x := by
  let i := RingHom.id (ResidueField D.D)
  let r := Nat.card (ResidueField B)ˣ
  let s := Nat.card (ResidueField D.D)ˣ
  have hc : ((r*s:ℕ) : ResidueField D.D) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (unit_number f) (unit_number i)
  refine tame_same hc ?_ ?_ ?_
  · rw [pow_mul,show seedFactor f η j' z ^ r = 1 from
      (lift_tame f (reducedFactor η j')).choose_spec.1 z,one_pow]
  · have he : teich K κ x ^ s = 1 := (lift_tame i (digitChar K κ)).choose_spec.1 x
    change (teich K κ x ^ ((1:ℤ)-n))^(r*s) = 1
    rw [mul_comm r,pow_mul,← zpow_natCast _ s,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      he,one_zpow,one_pow]
  rw [finite_red]
  exact (tameCharacter.scalar f (reducedFactor η j') z).symm.trans h


end Tate
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.SmallerCMWindow
section



/-! # Open normal subgroups in the base field controlling restriction to the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

theorem shrink (R : FieldView L A) (U : OpenNormalSubgroup (GK L))
    (H : OpenNormalSubgroup (GK A)) :
    ∃ V : OpenNormalSubgroup (GK L), V.toSubgroup ≤ U.toSubgroup ∧
      ∀ x, R.emb x ∈ V.toSubgroup → x ∈ H.toSubgroup := by
  haveI := compact_galois (K := L)
  haveI := top_group (K := L)
  haveI : TotallyDisconnectedSpace (GK L) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  have ho := U.toOpenSubgroup.isOpen'.inter
    (R.open_embedding.isOpenMap _ H.toOpenSubgroup.isOpen')
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho
    ⟨U.toSubgroup.one_mem,1,H.toSubgroup.one_mem,map_one _⟩
  refine ⟨V,fun _ h ↦ (hV h).1,?_⟩
  intro x hx
  obtain ⟨g,hg,he⟩ := (hV hx).2
  exact R.injective he ▸ (show g ∈ H.toSubgroup from hg)

end Completions

end BUFM.PositiveBG

end
end


-- Positive.LevelsAfterChange
section




/-! # The remaining adelic assertion after the choice of the CM field and the local models -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

/-- The automorphic assertion is kept separate from the existence of
a field with the required local degrees. Both stages in the change of
field are recorded, as is the uniform bound at p. -/
def LevelsAfterChange (E : Arithmetic.{u}) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) (l : ℕ) (κ : ℤ_[p] →+* s.R.D) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b l R →
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b l) (f : w.FramesAt κ), (w.atSystem E f hc).AllMarkings E

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ConstructAfterChange
section


/-! # Assembling the real tower, marked CM field and integral ordinary data -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

omit [NumberField M] in
theorem Prescriptions.finish (a : s.Prescriptions I Q W₀ C)
    (B : AtCoefficient.LocalLaws.{u}) (Z₀ : SolubleLaws.{u}) (hr : RealBase L)
    {φ : F →+* ℂ} (hc : RealLift φ c) (hf : SinglePrime.FullInertia F p)
    (hk : Function.Injective κ)
    (ho : ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn κ s.r w H₀)
    (r : RootList p l (Rows (D.JAny × Fin n) O) s.R.D)
    (b₀ : ℕ) (hb : ∀ b ≥ b₀, CharacterBounds N p b)
    (h : LevelsAfterChange E a H₀ l κ) : Constructed E Y := by
  obtain ⟨V₀,hl,hu⟩ := shrink Q a.D₀ H₀
  have hm : 0 < Requirements.copies (D.JAny × Fin n) O := pow_pos (by decide) _
  obtain ⟨A,_,_,_,R,j,b,hb',hj,d⟩ := Z₀.real_field E hr a.B a.finite a.normal V₀ a.finitely
    (mem_active.mp a.contains).1 a.threshold (Fintype.card (Rows (D.JAny × Fin n) O)) b₀ l hm
  have hd : LocallySplit R a.D₀ a.d := fun y hy w hw g hg ↦ hl (d.small y hy w hw g hg)
  obtain ⟨_,_,K,_,_,_,_,_,_,_,_,V',Z,X,e⟩ := a.over_real hc d.totally d.avoid hd
  letI := (RationalSet.finite A a.finitely).fintype
  apply Constructed.over e.base e.prior Z
  intro H
  obtain ⟨w,⟨f⟩⟩ := e.framed E H B hf hk ho hu d r
  let hc := hb b hb'
  have hs := h A R K V' Z X e hu d hj hc H w f
  exact ⟨(w.atFrames E f).choice hc,(w.atSystem E f hc).from_levels hs (w.params.unit E)⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
