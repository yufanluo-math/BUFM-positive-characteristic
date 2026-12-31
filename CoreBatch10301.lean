import CoreBatch10295
import CoreBatch10289
import CoreBatch10275
import CoreBatch10273


-- Positive.AuxiliaryOrdinaryLift
section



/-! # Automorphic lifts of weight zero that are split ordinary at the auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace InductionSpectrum
variable (D : InductionSpectrum.{u})

/-- A witness in characteristic zero. The cuspidal datum has all weights
and the trace function on the full group, including every good Frobenius
power. The multiplier and the local unramified characters are explicit. -/
structure Witness (T : GK K →* GL ι ℤ_[ℓ]) (J : GL ι ℤ_[ℓ]) : Prop where
  positive : 0 < Fintype.card ι
  even : Even (Fintype.card ι)
  skew : J.valᵀ = -J.val
  pairing : ∀ g, (T g).valᵀ * J.val * (T g).val =
    (normPower ℓ (Fintype.card ι) K g).val • J.val
  continuous : ∀ m, IsLocallyConstant fun g ↦ (toZModPow m).mapMatrix (T g).val
  conductor : ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, Primes.Unramified T v
  localType : ∀ v : PointAt K ℓ, SplitCharacters ℓ T v.w
  unramifiedCusp : D.cusp ℓ (Fintype.card ι) ⊤ (fun g ↦ (T g).val.trace)
    (fun _ _ ↦ Set.univ)

def reductionOf (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (S : GK K → GL ι k) : Prop :=
  ∃ (T : GK K →* GL ι ℤ_[ℓ]) (J : GL ι ℤ_[ℓ]) (Q : GL ι k),
    D.Witness T J ∧ CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g)) ∧
    ∀ g, (S g).val * Q.val = Q.val * (GeneralLinearGroup.map (redRing k) (T g)).val

def real (R : RealParameters.{u}) : RealParameters.{u} where
  ordinary := R.ordinary
  cusp := R.cusp
  residual := fun {ℓ} [_] ↦ D.reductionOf ℓ

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ResidualByInduction
section


/-! # Rebasing residual automorphy and recognizing the prescribed auxiliary representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace InductionSpectrum
variable (D : InductionSpectrum.{u})

theorem invariant (R : RealParameters.{u}) : (D.real R).invariant := by
  intro ℓ _ K k _ _ _ _ _ ι _ _ S T hs P hP
  obtain ⟨U,J,Q,hw,hc,hq⟩ := hs
  refine ⟨U,J,P*Q,hw,hc,?_⟩
  intro g
  rw [Units.val_mul,← mul_assoc,hP,mul_assoc,hq,← mul_assoc]

theorem recognize (H : D.CyclicLaws) (R : RealParameters.{u}) : Recognition (D.real R) := by
  intro ℓ _ K ι k _ _ _ _ _ _ _ o σ c θ s hK hℓ he ha hc
  let J := Integral.pairing s (normPower ℓ (Fintype.card ι) K)
  haveI : Nonempty ι := ⟨o⟩
  obtain ⟨hs,hp⟩ := ha.polarization s he
  have hW : D.Witness (Integral.induce s θ) J :=
    ⟨Fintype.card_pos,he,hs,hp,ha.continuous s,ha.ramification s,
      fun v ↦ ha.split_at s v.char v.above,s.cuspidal H hK hℓ ha⟩
  refine ⟨Integral.induce s θ,J,1,hW,?_,?_⟩
  · simpa only [reduction] using hc
  intro g
  simp [reduction]

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryLiftSimple
section



/-! # Absolute irreducibility of any integral lift of the auxiliary reduction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open SingleBlock
variable {T : GK K →* GL ι ℤ_[ℓ]} {E : Type u} [Field E]

omit [NumberField K] [Finite k] in
theorem residual_range
    (h : CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g)))
    (j : k →+* E) :
    Simple ((GeneralLinearGroup.map (j.comp (redRing k))).comp T).range := by
  intro W hW
  apply h E j W
  intro g x hx
  exact hW _ ⟨g.val,rfl⟩ x hx

omit [NumberField K] [Finite k] in
theorem lift_simple (A : Arithmetic.{u})
    (h : CyclotomicSimple ℓ (fun g ↦ GeneralLinearGroup.map (redRing k) (T g)))
    (i : ℤ_[ℓ] →+* E) (hi : Function.Injective i) :
    Simple ((GeneralLinearGroup.map i).comp T).range := by
  let e : ULift.{u} ℤ_[ℓ] ≃+* ℤ_[ℓ] := ULift.ringEquiv
  let j := algebraMap k (AlgebraicClosure k)
  let s := (GeneralLinearGroup.map e.symm.toRingHom).comp T
  let f := (j.comp (redRing k)).comp e.toRingHom
  have hs : Simple (byMap f s).range := residual_range h j
  exact across_fields A f (i.comp e.toRingHom) (hi.comp e.injective) hs

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.NormalizedDuality
section


/-! # Self-duality of all normalized trace powers from the integral pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open SingleBlock
variable {T : GK K →* GL ι ℤ_[ℓ]} {E : Type u} [Field E]

namespace InductionSpectrum
variable {D : InductionSpectrum.{u}} {J : GL ι ℤ_[ℓ]}

theorem Witness.dual (h : D.Witness T J) (g : GK K) :
    (T g).val.trace = (normPower ℓ (Fintype.card ι) K g).val * (T g⁻¹).val.trace := by
  have he := congrArg (fun X ↦ J⁻¹.val * X * (T g⁻¹).val) (h.pairing g)
  dsimp only at he
  rw [map_inv,Matrix.mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,
    smul_mul_assoc,one_mul,mul_assoc, mul_assoc,← Units.val_mul,mul_inv_cancel,
    Units.val_one,mul_one] at he
  have hf := congrArg Matrix.trace he
  rw [map_inv]
  rwa [trace_mul_comm,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one,
    trace_transpose,trace_smul,smul_eq_mul] at hf

theorem Witness.powers (h : D.Witness T J) (g : GK K) (m : ℕ) :
    ((T g).val ^ m).trace =
      (normPower ℓ (Fintype.card ι) K g).val ^ m * ((T g⁻¹).val ^ m).trace := by
  simpa only [map_pow,← inv_pow,Units.val_pow_eq_pow_val] using h.dual (g ^ m)

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryCongruence
section


/-! # The residual premise of ordinary lifting in terms of a second ordinary representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open SingleBlock
variable {T : GK K →* GL ι ℤ_[ℓ]} {E : Type u} [Field E]

namespace InductionSpectrum
variable (D : InductionSpectrum.{u})

/-- For use with BLGGT, Theorems 2.1.1 and 2.4.1 in the totally real
case. A second representation is split ordinary and unramified on the
automorphic side above ℓ. Its normalized traces are those of its dual
at every power, the strong multiplicity one criterion for self-duality.
It is absolutely irreducible in characteristic zero and has the given
residual representation, up to an explicit change of basis. -/
structure OrdinaryWitness (T : GK K →* GL ι ℤ_[ℓ]) : Prop where
  positive : 0 < Fintype.card ι
  even : Even (Fintype.card ι)
  continuous : ∀ m, IsLocallyConstant fun g ↦ (toZModPow m).mapMatrix (T g).val
  conductor : ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, Primes.Unramified T v
  localType : ∀ v : PointAt K ℓ, SplitCharacters ℓ T v.w
  simple : ∀ (E : Type u) [Field E] (i : ℤ_[ℓ] →+* E), Function.Injective i →
    Simple ((GeneralLinearGroup.map i).comp T).range
  cusp : D.cusp ℓ (Fintype.card ι) ⊤ (fun g ↦ (T g).val.trace) (fun _ _ ↦ Set.univ)
  dual : ∀ (g : GK K) (m : ℕ), ((T g).val ^ m).trace =
    (normPower ℓ (Fintype.card ι) K g).val ^ m * ((T g⁻¹).val ^ m).trace

def congruent (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (S : GK K → GL ι k) : Prop :=
  ∃ (T : GK K →* GL ι ℤ_[ℓ]) (Q : GL ι k), D.OrdinaryWitness T ∧
    ∀ g, (S g).val * Q.val = Q.val * (GeneralLinearGroup.map (redRing k) (T g)).val

def ordinary (R : RealParameters.{u}) : RealParameters.{u} where
  ordinary := R.ordinary
  cusp := R.cusp
  residual := fun {ℓ} [_] ↦ D.congruent ℓ

omit [Finite k] in
theorem ordinary_lift (A : Arithmetic.{u}) {S : GK K → GL ι k} (h : D.reductionOf ℓ S) :
    D.congruent ℓ S := by
  obtain ⟨t,J,Q,ht,hc,hq⟩ := h
  exact ⟨t,Q,⟨ht.positive,ht.even,ht.continuous,ht.conductor,ht.localType,
    fun _ _ i hi ↦ lift_simple A hc i hi,ht.unramifiedCusp,ht.powers⟩,hq⟩

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AfterOrdinaryLifting
section


/-! # The residual hypothesis for totally real ordinary lifting -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace InductionSpectrum
variable (D : InductionSpectrum.{u})

theorem real_lifting (A : Arithmetic.{u}) (R : RealParameters.{u})
    (h : (D.ordinary R).lifting) : (D.real R).lifting := by
  intro ℓ _ K E Ω _ _ _ _ _ _ _ _ ι _ _ V _ r J κ b i hK hn hℓ hz hb
    hs ht hc hf ho hi hj hr
  exact h hK hn hℓ hz hb hs ht hc hf ho hi hj (D.ordinary_lift A hr)

theorem real_laws (A : Arithmetic.{u}) (R : RealParameters.{u}) {B : Parameters.{u}}
    {A₀ : Spectra.{u}} (h : (D.ordinary R).lifting) (ht : R.galois B A₀) :
    RealParameterLaws (D.real R) B A₀ :=
  ⟨D.invariant R,D.real_lifting A R h,ht⟩

end InductionSpectrum

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AdequacyDefinition
section



/-! # The four adequacy conditions of BLGGT, pp. 539–540, in cocycle coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace LargeResidual
open AuxiliaryPrime Dwork.Binary
variable {ℓ n : ℕ} {K ι k F : Type u} [Field k] [Field F] [Field K]
    [Fintype ι] [LinearOrder ι] (H : Subgroup (GL ι F))
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000


/-- The coefficient module of trace-zero matrices is written as a
condition on the values so the conjugation and trace are explicit. -/
def adjoint (g : H) (A : Matrix ι ι F) : Matrix ι ι F := g.val.val * A * g.val⁻¹.val

structure Adequate (ℓ : ℕ) : Prop where
  scalarH1 : ∀ f : H → F, (∀ g h, f (g*h) = f g + f h) → ∀ g, f g = 0
  adjointH1 : ∀ f : H → Matrix ι ι F, (∀ g, (f g).trace = 0) →
    (∀ g h, f (g*h) = f g + adjoint H g (f h)) →
      ∃ A : Matrix ι ι F, A.trace = 0 ∧ ∀ g, f g = adjoint H g A - A
  adjointH0 : ∀ A : Matrix ι ι F, A.trace = 0 → (∀ g, adjoint H g A = A) → A = 0
  span : Submodule.span F {M : Matrix ι ι F | ∃ g : H, Nat.Coprime (orderOf g) ℓ ∧
    g.val.val = M} = ⊤

def generated (ℓ : ℕ) : Subgroup (GL ι F) :=
  Subgroup.closure {g | g ∈ H ∧ ∃ r : ℕ, g^(ℓ^r) = 1}

def Constituent (ℓ : ℕ) (U : Submodule F (ι → F)) :=
  U ≠ ⊥ ∧ Invariant (generated H ℓ) U ∧
    ∀ W : Submodule F (ι → F), W ≤ U → Invariant (generated H ℓ) W → W = ⊥ ∨ W = U

/-- BLGGT, Proposition 2.1.2. The bound is quantified over the
irreducible submodules instead of introducing their maximum dimension. -/
def LargePrimeTheorem.{a} : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι F : Type a} [Fintype ι] [LinearOrder ι]
    [Field F] [CharP F ℓ] [IsAlgClosed F] [Algebra (ZMod ℓ) F]
    [Algebra.IsAlgebraic (ZMod ℓ) F] {H : Subgroup (GL ι F)}, Finite H →
    0 < Fintype.card ι → Simple H →
    (∀ W, Constituent H ℓ W → 2*(finrank F W + 1) ≤ ℓ) → Adequate H ℓ

end LargeResidual
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AdequacyAtFiniteFields
section


/-! # Applying the dimension bound to the image of a representation over a finite field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace LargeResidual
open AuxiliaryPrime Dwork.Binary
variable {ℓ n : ℕ} {K ι k F : Type u} [Field k] [Field F] [Field K]
    [Fintype ι] [LinearOrder ι] (H : Subgroup (GL ι F))
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000


variable {G : Type u} [Group G] [Fact ℓ.Prime] [Finite k] [CharP k ℓ]

abbrev geometric (r : G →* GL ι k) :=
  (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp r

theorem finite_geometric (r : G →* GL ι k) : Finite (geometric r).range := by
  unfold geometric
  rw [MonoidHom.range_comp]
  apply Set.finite_coe_iff.mpr
  rw [Subgroup.coe_map]
  exact (Set.toFinite _).image _

theorem bound (T : LargePrimeTheorem.{u}) {r : G →* GL ι k}
    (hn : 0 < Fintype.card ι) (hl : 2*(Fintype.card ι + 1) ≤ ℓ)
    (hs : Simple (geometric r).range) : Adequate (geometric r).range ℓ := by
  letI := ZMod.algebra k ℓ
  haveI : Module.Finite (ZMod ℓ) k := Module.Finite.of_finite
  haveI := Algebra.IsAlgebraic.trans (ZMod ℓ) k (AlgebraicClosure k)
  apply T (finite_geometric r) hn hs
  intro W _
  have hw := W.finrank_le
  rw [Module.finrank_pi] at hw
  omega

end LargeResidual
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AdequateCyclotomicRestriction
section


/-! # Full residual irreducibility and adequacy after restriction to the cyclotomic kernel -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace LargeResidual
open AuxiliaryPrime Dwork.Binary
variable {ℓ n : ℕ} {K ι k F : Type u} [Field k] [Field F] [Field K]
    [Fintype ι] [LinearOrder ι] (H : Subgroup (GL ι F))
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000


variable [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} (r : GK K →* GL ι V.D)

abbrev reduction := (GeneralLinearGroup.map (residue V.D)).comp r

abbrev restricted := (reduction r).comp (epsBar K ℓ).ker.subtype

theorem simple (h : CyclotomicSimple ℓ (latticeBar r)) :
    Simple (geometric (reduction r)).range := by
  intro W hW
  apply h.full _ (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))) W
  exact fun g x hx ↦ hW _ ⟨g,rfl⟩ x hx

theorem adequate (T : LargePrimeTheorem.{u}) (hn : 0 < Fintype.card ι)
    (hl : 2*(Fintype.card ι + 1) ≤ ℓ)
    (h : CyclotomicSimple ℓ (latticeBar r)) :
    Adequate (geometric (restricted r)).range ℓ := by
  apply bound T hn hl
  intro W hW
  apply h _ (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))) W
  exact fun g x hx ↦ hW _ ⟨g,rfl⟩ x hx

end LargeResidual
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SimpleSubquotientsOfTheRestriction
section


/-! # Irreducible subquotients on restriction to a normalized subgroup -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


structure SimpleSection (N : Subgroup (GL ι F)) (U V : Submodule F (ι → F)) : Prop where
  below : U < V
  lower : Invariant N U
  upper : Invariant N V
  minimal : ∀ X, U ≤ X → X ≤ V → Invariant N X → X = U ∨ X = V

theorem add_invariant (hu : Invariant N U) (hv : Invariant N V) :
    Invariant N (U ⊔ V) := by
  intro a ha x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu a ha y hy,_,hv a ha z hz,(map_add _ _ _).symm⟩

theorem outside (hs : Simple H) (hz : Z ≠ ⊥) (hw : W ≠ ⊤) :
    ∃ g ∈ H, ¬ Z.map (action g) ≤ W := by
  by_contra! he
  let T : Submodule F (ι → F) := ⨅ g : H, W.comap (action g.val)
  have ht (x : ι → F) : x ∈ T ↔ ∀ g : H, action g.val x ∈ W := Submodule.mem_iInf _
  have hzt : Z ≤ T := by
    intro x hx
    exact (ht x).mpr fun g ↦ he _ g.property (Submodule.mem_map.mpr ⟨_,hx,rfl⟩)
  have htw : T ≤ W := by
    intro x hx
    simpa using (ht x).mp hx 1
  have inv : Invariant H T := by
    intro a ha x hx
    apply (ht _).mpr
    intro g
    have h := (ht x).mp hx (g * ⟨a,ha⟩)
    rw [Subgroup.coe_mul,map_mul] at h
    exact h
  rcases hs T inv with h|h
  · exact hz (bot_unique (hzt.trans_eq h))
  · exact hw (top_unique (h.ge.trans htw))
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.BoundingTheDimensionOfEverySimpleSection
section


/-! # The dimension of every simple section is bounded by any nonzero stable subspace -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


theorem SimpleSection.enlarge (t : SimpleSection N U V) :
    ∃ W : Submodule F (ι → F), Invariant N W ∧ V ⊓ W = U ∧ W ≠ ⊤ ∧
      ∀ Y : Submodule F (ι → F), Invariant N Y → ¬ Y ≤ W → V ≤ W ⊔ Y := by
  let S := {X : Submodule F (ι → F) | Invariant N X ∧ V ⊓ X = U}
  have hu : U ∈ S := ⟨t.lower,inf_eq_right.mpr t.below.le⟩
  obtain ⟨W,⟨hW,he⟩,hmax⟩ := wellFounded_gt.has_min S ⟨U,hu⟩
  refine ⟨W,hW,he,?_,?_⟩
  · rintro rfl
    rw [inf_top_eq] at he
    exact t.below.ne he.symm
  · intro Y hY hn
    have hw : W < W ⊔ Y := lt_of_le_of_ne le_sup_left (fun e ↦ hn (e.ge.trans' le_sup_right))
    have hi := add_invariant hW hY
    have hc : Invariant N (V ⊓ (W ⊔ Y)) := by
      intro a ha x hx
      exact ⟨t.upper a ha x hx.1,hi a ha x hx.2⟩
    rcases t.minimal _ (he.ge.trans (inf_le_inf_left _ hw.le)) inf_le_left hc with h|h
    · exact (hmax _ ⟨hi,h⟩ hw).elim
    · exact h.ge.trans inf_le_right

theorem SimpleSection.bound (t : SimpleSection N U V) (hs : Simple H) (hN : H ≤ N.normalizer)
    (hz : Z ≠ ⊥) (hZ : Invariant N Z) :
    finrank F (V ⧸ U.submoduleOf V) ≤ finrank F Z := by
  obtain ⟨W,hW,he,hn,hmax⟩ := t.enlarge
  obtain ⟨g,hg,hne⟩ := outside hs hz hn
  have hi : Invariant N (Z.map (action g)) :=
    fun a ha ↦ conjugate (hZ _ ((Subgroup.mem_normalizer_iff''.mp (hN hg) a).mp ha))
  have hmono := Submodule.finrank_mono (sup_le (hmax _ hi hne) le_sup_left)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq W (Z.map (action g))
  rw [he] at h₁
  rw [map_rank] at h₂
  have h₃ := Submodule.finrank_quotient_add_finrank (U.submoduleOf V)
  rw [(Submodule.submoduleOfEquivOfLe t.below.le).finrank_eq] at h₃
  omega
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.LiftsDivisibleByEveryPrimeToEllInteger
section


/-! # Preserving a finite primary image while varying the lift -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}

namespace CompactSylow
variable {G T D : Type u} [Group G] [Group T] [Group D]
    [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* T} {g : G →* D}
    {x y : G} {P : Subgroup G}

omit [IsTopologicalGroup G] in
theorem pick {s : Set G} (h : IsLocallyConstant f) (hx : x ∈ closure s) :
    ∃ y ∈ s, f y = f x := by
  obtain ⟨y,he,hy⟩ := mem_closure_iff.mp hx _ (h.isOpen_fiber (f x)) rfl
  exact ⟨y,hy,he⟩

def lifts (f : G →* T) (x : G) (m : ℕ) : Set G :=
  {y | ∃ b : ℕ, m ∣ b ∧ y = x^b ∧ f y = f x}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem exists_lift (h : ∃ r : ℕ, f x ^ (ℓ^r) = 1) {m : ℕ} (hm : ℓ.Coprime m) :
    (lifts f x m).Nonempty := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (hm.pow_left r) 1 0
  have he := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hr) hb
  refine ⟨x^b,b,Nat.modEq_zero_iff_dvd.mp hb',rfl,?_⟩
  rw [map_pow,← pow_mod_orderOf]
  exact (congrArg (fun j : ℕ ↦ f x ^ j) he).trans ((pow_mod_orderOf (f x) 1).trans (pow_one _))

omit [IsTopologicalGroup G] in
theorem joint_lift [CompactSpace G] (h : ∃ r : ℕ, f x ^ (ℓ^r) = 1) :
    ∃ y : G, ∀ m : ℕ, ℓ.Coprime m → y ∈ closure (lifts f x m) := by
  let s : {m : ℕ // ℓ.Coprime m} → Set G := fun m ↦ closure (lifts f x m)
  have hd : Directed (· ⊇ ·) s := by
    intro m n
    have d (a b : ℕ) (ha : a ∣ b) : closure (lifts f x b) ⊆ closure (lifts f x a) := by
      apply closure_mono
      rintro z ⟨j,hj,e,r⟩
      exact ⟨j,ha.trans hj,e,r⟩
    exact ⟨⟨m.val*n.val,m.property.mul_right n.property⟩,d _ _ (dvd_mul_right _ _),
      d _ _ (dvd_mul_left _ _)⟩
  letI : Nonempty {m : ℕ // ℓ.Coprime m} := ⟨⟨1,Nat.coprime_one_right _⟩⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s hd
    (fun m ↦ (exists_lift h m.property).mono subset_closure)
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  exact ⟨y,fun m hm ↦ Set.mem_iInter.mp hy ⟨m,hm⟩⟩

end CompactSylow
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.NormalityOfTheSubgroupGeneratedByPrimePowerElements
section


/-! # The normal subgroup generated by elements of prime power order -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


theorem normalize_generated (H : Subgroup (GL ι F)) (ℓ : ℕ) :
    H ≤ (generated H ℓ).normalizer := by
  have one_way (a : GL ι F) (ha : a ∈ H) (x : GL ι F) (hx : x ∈ generated H ℓ) :
      a * x * a⁻¹ ∈ generated H ℓ := by
    let e := MulAut.conj a
    have h : generated H ℓ ≤ (generated H ℓ).comap e.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro y ⟨hy,k,hk⟩
      change a * y * a⁻¹ ∈ generated H ℓ
      exact Subgroup.subset_closure ⟨H.mul_mem (H.mul_mem ha hy) (H.inv_mem ha),k,
        by rw [conj_pow,hk,mul_one,mul_inv_cancel]⟩
    exact h hx
  intro a ha
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨one_way a ha x,fun e ↦ ?_⟩
  simpa [mul_assoc] using one_way _ (H.inv_mem ha) _ e

def powerSubgroup (H : Subgroup (GL ι F)) (ℓ : ℕ) :=
  Subgroup.closure {g | g ∈ H ∧ ∃ r : ℕ, orderOf g = ℓ^r}

theorem generated_eq [Fact ℓ.Prime] (H : Subgroup (GL ι F)) :
    generated H ℓ = powerSubgroup H ℓ := by
  unfold generated powerSubgroup
  congr 1
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : ℓ.Prime)).mp
      (orderOf_dvd_of_pow_eq_one hr)
    exact ⟨k,hk⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,hr ▸ pow_orderOf_eq_one x⟩
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.APrimaryLiftInEveryFiniteQuotient
section


/-! # A lift with primary image under every locally constant homomorphism -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}

namespace CompactSylow
variable {G T D : Type u} [Group G] [Group T] [Group D]
    [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* T} {g : G →* D}
    {x y : G} {P : Subgroup G}

def primary (ℓ : ℕ) (x : G) : Prop :=
  ∀ {T : Type u} [Group T] (f : G →* T), IsLocallyConstant f → ∃ r : ℕ, f x ^ (ℓ^r) = 1

omit [IsTopologicalGroup G] in
theorem lift_primary [CompactSpace G] [Fact ℓ.Prime] (hf : IsLocallyConstant f)
    (hx : ∃ r : ℕ, f x ^ (ℓ^r) = 1) :
    ∃ y, f y = f x ∧ primary ℓ y := by
  obtain ⟨y,hy⟩ := joint_lift hx
  obtain ⟨_,⟨_,_,_,e⟩,e'⟩ := pick hf (hy 1 (Nat.coprime_one_right ℓ))
  refine ⟨y,e'.symm.trans e,?_⟩
  intro T _ g hg
  haveI : Finite g.range := hg.range_finite.to_subtype
  have hp := Fact.out (p:=ℓ.Prime)
  obtain ⟨r,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos (g.rangeRestrict x)).ne' ℓ hp.ne_one
  obtain ⟨_,⟨b,⟨j,rfl⟩,rfl,_⟩,hz⟩ :=
    pick hg (hy m (hp.coprime_iff_not_dvd.mpr hm))
  have h : g x ^ (ℓ ^ r * m) = 1 := by
    rw [← he]
    exact congrArg Subtype.val (pow_orderOf_eq_one (g.rangeRestrict x))
  refine ⟨r,?_⟩
  rw [← hz,map_pow,← pow_mul,show m*j*ℓ^r = ℓ^r*m*j by ring,pow_mul,h,one_pow]

omit [IsTopologicalGroup G] in
theorem primary.closure {s : Set G} (h : ∀ y ∈ s, primary ℓ y) (hx : x ∈ closure s) :
    primary ℓ x := by
  intro T _ f hf
  obtain ⟨y,hy,he⟩ := pick hf hx
  rw [← he]
  exact h y hy f hf

end CompactSylow
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.TheLargestDimensionForTheTwoDefinitions
section


/-! # A common maximum for irreducible submodules and simple sections -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


def submoduleSizes (N : Subgroup (GL ι F)) : Set ℕ :=
  {d | ∃ Z : Submodule F (ι → F), SimpleSection N ⊥ Z ∧ finrank F Z = d}

def sectionSizes (N : Subgroup (GL ι F)) : Set ℕ :=
  {d | ∃ U V : Submodule F (ι → F), SimpleSection N U V ∧
    finrank F (V ⧸ U.submoduleOf V) = d}

theorem bottom_section :
    SimpleSection (generated H ℓ) ⊥ Z ↔ Constituent H ℓ Z := by
  constructor
  · intro t
    refine ⟨t.below.ne',t.upper,fun W hw ↦ t.minimal W bot_le hw⟩
  · rintro ⟨hz,hZ,hs⟩
    refine ⟨bot_lt_iff_ne_bot.mpr hz,?_,hZ,fun W _ hw ↦ hs W hw⟩
    intro a _ x hx
    simp [show x = 0 from hx]

theorem irreducible_below (N : Subgroup (GL ι F)) (hn : 0 < Fintype.card ι) :
    ∃ Z : Submodule F (ι → F), SimpleSection N ⊥ Z := by
  letI := Fintype.card_pos_iff.mp hn
  let S := {Z : Submodule F (ι → F) | Z ≠ ⊥ ∧ Invariant N Z}
  have ht : ⊤ ∈ S := ⟨top_ne_bot,fun _ _ _ _ ↦ Submodule.mem_top⟩
  obtain ⟨Z,⟨hz,hZ⟩,hm⟩ := wellFounded_lt.has_min S ⟨_,ht⟩
  refine ⟨Z,bot_lt_iff_ne_bot.mpr hz,?_,hZ,?_⟩
  · intro a _ x hx
    simp [show x = 0 from hx]
  intro W _ hw hW
  exact or_iff_not_imp_left.mpr (fun he ↦ hw.eq_of_not_lt (hm _ ⟨he,hW⟩))

theorem submodule_is_section (N : Subgroup (GL ι F)) :
    submoduleSizes N ⊆ sectionSizes N := by
  rintro d ⟨Z,t,rfl⟩
  refine ⟨⊥,Z,t,?_⟩
  have eq := Submodule.finrank_quotient_add_finrank ((⊥ : Submodule F (ι → F)).submoduleOf Z)
  rw [(Submodule.submoduleOfEquivOfLe (bot_le : (⊥ : Submodule F (ι → F)) ≤ Z)).finrank_eq] at eq
  simpa using eq

theorem greatest_sizes (hs : Simple H) (hn : H ≤ N.normalizer)
    (t : SimpleSection N ⊥ Z) :
    IsGreatest (submoduleSizes N) (finrank F Z) ∧
    IsGreatest (sectionSizes N) (finrank F Z) := by
  have hm : finrank F Z ∈ submoduleSizes N := ⟨Z,t,rfl⟩
  have hb : IsGreatest (sectionSizes N) (finrank F Z) := by
    refine ⟨submodule_is_section _ hm,?_⟩
    rintro d ⟨U,V,q,rfl⟩
    exact q.bound hs hn t.below.ne' t.upper
  exact ⟨⟨hm,fun _ h ↦ hb.2 (submodule_is_section _ h)⟩,hb⟩
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.MaximalClosedProEllSubgroups
section


/-! # Sylow pro-ℓ subgroups detected in finite images of the ambient profinite group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}

namespace CompactSylow
variable {G T D : Type u} [Group G] [Group T] [Group D]
    [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* T} {g : G →* D}
    {x y : G} {P : Subgroup G}

def Pro (ℓ : ℕ) (P : Subgroup G) : Prop :=
  IsClosed (P : Set G) ∧ ∀ x ∈ P, primary ℓ x

omit [IsTopologicalGroup G] in
theorem pro_iff : Pro ℓ P ↔ IsClosed (P : Set G) ∧
    ∀ {T : Type u} [Group T] (f : G →* T), IsLocallyConstant f → IsPGroup ℓ (P.map f) := by
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro hp T _ f hf y
    obtain ⟨x,hx,hxy⟩ := y.property
    obtain ⟨r,hr⟩ := hp x hx f hf
    refine ⟨r,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow,← hxy]
    exact hr
  · intro hp x hx T _ f hf
    obtain ⟨r,hr⟩ := hp f hf ⟨_,x,hx,rfl⟩
    exact ⟨r,congrArg Subtype.val hr⟩

theorem cyclic_pro (h : primary ℓ x) : Pro ℓ (Subgroup.zpowers x).topologicalClosure := by
  refine ⟨Subgroup.isClosed_topologicalClosure _,fun y hy ↦
    primary.closure (s:=(Subgroup.zpowers x : Set G)) ?_ hy⟩
  intro z hz T _ f hf
  obtain ⟨r,hr⟩ := h f hf
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ⟨r,by rw [map_zpow,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
    hr,one_zpow]⟩

theorem extend_primary (h : primary ℓ x) :
    ∃ P : Subgroup G, Maximal (Pro ℓ) P ∧ x ∈ P := by
  let S : Set (Subgroup G) := {P | Pro ℓ P}
  have hub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc hd y hy
    refine ⟨(sSup c).topologicalClosure,⟨Subgroup.isClosed_topologicalClosure _,?_⟩,
      fun z hz ↦ (le_sSup hz).trans (Subgroup.le_topologicalClosure _)⟩
    intro t ht
    refine primary.closure (s:=(sSup c : Subgroup G)) ?_ ht
    intro a ha
    obtain ⟨Q,hQ,hq⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y,hy⟩ hd.directedOn).mp ha
    exact (hc hQ : Pro ℓ Q).2 _ hq
  obtain ⟨Q,hQ,hq⟩ := zorn_le_nonempty₀ S hub _ (cyclic_pro h)
  exact ⟨Q,hq,hQ ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers x))⟩

end CompactSylow
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end
