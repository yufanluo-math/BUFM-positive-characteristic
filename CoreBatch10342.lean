import CoreBatch10281
import CoreBatch10334
import CoreBatch10333
import CoreBatch10300
import CoreBatch10339
import CoreBatch10297
import CoreBatch00369
import CoreBatch10338
import CoreBatch00364
import CoreBatch10283
import CoreBatch10299
import CoreBatch00299
import CoreBatch10261
import CoreBatch00381
import BUFM.LocalPrimes


-- Positive.PencilComparison
section




/-! # Comparison at an arbitrary automorphic specialization of the pencil -/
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
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
namespace AuxiliaryCM
open Completions SinglePlace Requirements
namespace Realization
variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
    [Algebra H K] {Q' : FieldView H K} {x' : GK H}
open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
set_option synthInstance.maxHeartbeats 800000
open OrderedFlag SingleBlock
open AuxiliaryPrime Specialization
variable {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}} {U₀ : Parameters.{u}}
    {D' : Dwork.Numbers} {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ parameter : K} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}
    {Δ : Type u} [Group Δ] {u₁ u₂ : Δ}
    {G : Dwork.GeometricFibre D' (Rows (D.JAny × Fin n) O) k₁ u₁ u₂}

omit [NumberField H] in
theorem compare_pencil (h : ParameterLaws U₀ Λ A₀) (hc : U₀.characters) (hp : p = 2)
    (hi : Nonreal K)
    (w : SmoothPencil Λ U₀ Q' x' t e₀ ζ ℓ t₁ G parameter) :
    GeometricComparison Λ A₀ Y Q' x' t e₀ ζ ℓ t₁ G parameter := by
  subst p
  cases w with
  | fibre κ j r ha hb hF =>
    refine .fibre κ j r ha hb ?_
    intro A B _ _ _ _ _ _ _ V₂ Z₂ Q₂ hr hd hq hA y φ hy hv
    exact observe_projectors Y h hc rfl hr (Nonreal.over hi) hd hA
      (hF V₂ Z₂ Q₂ hr hd hq y φ hy hv)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CurveOfSections
section




/-! # The matching curve obtained from the two coefficient systems -/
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
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {x : GK L}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {k : Type u} [CommRing k] [IsLocalRing k] {f : ResidueField U.D.D →+* ResidueField k}
    {D' : Dwork.Numbers} {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ₀ : N} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁] [Finite k₁]
    {P₀ : LinePaths pr D'.m}
namespace AuxiliaryCM
open Completions SinglePlace Requirements Dwork.Matching Dwork.Binary AuxiliaryPrime Specialization
namespace Realization
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 6000000
variable {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}} {Z₀ : Parameters.{u}}
    {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

omit [NumberField L] [NumberField N] in
theorem curve_sections (h : ParameterLaws Z₀ Λ A₀) (hc : Z₀.characters)
    (hp : p = 2) (hi : Nonreal N) (hP : P₀.Classifies)
    (Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁) (hz : Z.atZero = P₀.zero)
    (hs : OnSections (σ := component η) Λ Z₀ Q P₀ e₀ ζ₀ ℓ D₀ D₁ Z.loops)
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ : Dwork.Matching.Comparison _ _ _ _).Cover pr.ker) :
    DyadicCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z := by
  have hX : ∃ T : C.Scheme Z.atZero D'.m, ∀ {H : Type u} [Field H] [NumberField H] [Algebra L H]
      (w : FieldView L H) (u : T.X.A →ₐ[L] H),
      ∃ ht : u T.X.t ^ D'.m ≠ 1, (T.sectionAt w u).sectionMap = P₀.path w (u T.X.t) ht := by
    rw [hz]
    exact ⟨hP.scheme C,fun {_} _ _ _ w u ↦ hP.at_point C w u⟩
  obtain ⟨T,hT⟩ := hX
  refine .curve T ∅ Set.finite_empty ?_
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hq u hu y φ hy _
  obtain ⟨ht,he⟩ := hT w u
  apply compare_pencil Y h hc hp (Nonreal.over hi)
  dsimp only
  rw [he]
  exact hs w z Q' hr hd hq _ ht hu y φ hy

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.GeometryOfLine
section




/-! # Recovery of every matching model from the same Dwork systems -/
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
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM
open Completions SinglePlace Requirements
variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)
open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
set_option synthInstance.maxHeartbeats 800000
open AuxiliaryPrime Dwork.Binary
variable (A₀ : Spectra.{u}) {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r} {ζ₀ : N}
    {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
variable [Finite k₁] {U₁ : GK F →* (Two k₁)ˣ}
set_option maxHeartbeats 6500000

variable {Z₀ : Parameters.{u}}

include a in
theorem geometry_of_line (h : ParameterLaws Z₀ Λ A₀) (hc : Z₀.characters)
    (hp : p = 2) (ch : Primes.Chebotarev N)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (w : DworkLine Λ Z₀ Q a.degree ζ₀ e₀ (ResidueField k) ℓ k₁) :
    a.GeometricFibre Λ A₀ hx he e₀ ζ₀ f ℓ U₁ := by
  cases w with
  | systems pr cont T ht X₀ X₁ h₀ h₁ J₀ u v hs =>
    obtain ⟨Z,hZ,hJ⟩ := origin_pair ch (quadraticSign_ker Q a.degree) h₀ h₁ u v J₀
    refine .family pr cont X₀ X₁ Z ?_
    intro b₀ hb E C
    exact curve_sections Y h hc hp a.nonreal ht (η := a.source hx he)
      Z hZ (by rw [hJ]; exact hs) C

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FamiliesFromSystems
section



/-! # The dyadic families from cohomology and the arithmetic parameter laws -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

theorem dyadic_from_systems (E : Arithmetic.{u}) (A₀ : Spectra.{u}) (Λ : CoefficientTheory.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B) :
    DyadicFamilies Λ A₀ := by
  intro p n _ hp _ F _ _ _ _ φ c _ U _ V P Z _ _ Y
  intro L N _ _ _ _ _ _ _ _ _ I Q W a x ψ hx he D e ζ hζ s _ _ _ _ k _ _ _ _ f hk
  obtain ⟨b,hb⟩ := g Q a.real a.nonreal a.degree D ζ hζ e hk
  refine ⟨b,?_⟩
  intro ℓ _ hl hn hd T _ _ _
  have hL : Nat.card (ULift.{u} (ZMod ℓ)) = ℓ := (Nat.card_ulift _).trans (Nat.card_zmod ℓ)
  exact geometry_of_line a A₀ h hc hp (E.fields.split N) hx he (hb ℓ hl hn hd hL)

end BUFM.PositiveBG

end
end


-- Positive.RegularCMField
section


/-! # The action of odd-index cyclotomic powers on a set of even cardinality -/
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

variable {q n b : ℕ} [Fact q.Prime]

omit [LinearOrder ι] in
theorem quotient_card (he : q-1 = Fintype.card ι * b) :
    Nat.card (factors q b).range = Fintype.card ι := by
  haveI : Fact (q^1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  apply card_power
  rw [Nat.card_eq_fintype_card,ZMod.card_units,pow_one,he]

omit [LinearOrder ι] in
theorem regularCM (hr : RealBase K) (hs : Function.Surjective (epsilon K q)) (hq : 2 < q)
    (hb : Odd b) (he : q-1 = Fintype.card ι * b) : Nonempty (CMIndices K ι) := by
  classical
  haveI : Fact (q^1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  let A := (factors q b).range
  let f := (factors q b).rangeRestrict
  letI := Fintype.ofFinite A
  have hA : Nat.card A = Fintype.card ι := quotient_card he
  let e := Fintype.equivOfCardEq (α := ι) (β := A)
    (hA.symm.trans Nat.card_eq_fintype_card)
  let a₀ := f.comp (epsBar K q)
  have hu : Function.Surjective a₀ := (factors q b).rangeRestrict_surjective.comp (onto_bar hs)
  let φ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c,hc⟩ := real_at (hr φ)
  have hne : a₀ c ≠ 1 := by
    change f (epsBar K q c) ≠ 1
    rw [sign_bar q hc]
    exact neg_moved hq hb
  refine ⟨(translate e).comp a₀,c,e.symm 1,regular e hu hc.square hne,
    target_cyclic e hu,((local_bar (K := K) (q := q)).comp f).comp (translate e),
    ⟨φ,hc⟩,?_⟩
  intro ψ g hg
  change translate e (f (epsBar K q g)) = translate e (f (epsBar K q c))
  rw [sign_bar q hg,sign_bar q hc]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMIndicesExist
section



/-! # A cyclic CM orbit of the prescribed rank over every totally real field -/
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

omit [LinearOrder ι] in
theorem choose_indices (a : RationalInertia.{u}) (hr : RealBase K)
    (hn : 0 < Fintype.card ι) (he : Even (Fintype.card ι)) :
    Nonempty (CMIndices K ι) := by
  obtain ⟨B,hB⟩ := onto a K
  obtain ⟨q,hq,h₁,h₂,b,hb,h⟩ := odd_index_prime B (Fintype.card ι) hn he
  haveI : Fact q.Prime := ⟨hq⟩
  exact regularCM hr (hB q h₁) h₂ hb h

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PowerTracesFromSatake
section




/-! # Good power traces of a realization with a fixed comparison field -/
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}


omit [CharZero V.D] [Fact p.Prime] in
theorem traces (E : Arithmetic.{u}) (h : Realization W c t) :
    AtGood fun z : Frobenius N ↦ Primes.Unramified t z.v ∧ ∀ m : ℕ,
      (t (z.φ⁻¹ ^ m)).val.trace = c.j ((R.good z.v).val^m).trace := by
  let f := c.j.symm
  obtain ⟨D,hD,hd⟩ := good_coefficients (f:=f) (i:=RingEquiv.refl _) E h (fun _ ↦ rfl)
  refine ⟨D,hD,fun z hz ↦ ⟨(hd z hz).1,fun m ↦ ?_⟩⟩
  have ht : ((t z.φ⁻¹).val ^ m).trace = ((matrix f R z.v)^m).trace :=
    (hd z hz).2.powers m
  rw [map_pow,Units.val_pow_eq_pow_val,ht]
  exact (f.symm_apply_apply _).symm.trans (congrArg f.symm (trace_at R z.v m))
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeakBaseChangeTraces
section




/-! # Weak base change and the trace of restriction at almost all places -/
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}


omit [CharZero V.D] [Fact p.Prime] in
theorem first (E : Arithmetic.{u}) (h : Realization W c t) :
    AtGood fun z : Frobenius N ↦ (t z.φ⁻¹).val.trace = c.j (R.good z.v).val.trace := by
  obtain ⟨D,hD,hd⟩ := traces E h
  exact ⟨D,hD,fun z hz ↦ by simpa only [pow_one] using (hd z hz).2 1⟩

omit [CharZero V.D] [Fact p.Prime] in
theorem restricted (E : Arithmetic.{u}) (Z : FieldView N K) (h : Realization W c t)
    (h' : Realization W' c q) (he : R.transfer S) :
    AtGood fun z : Frobenius K ↦ ((t.comp Z.emb) z.φ⁻¹).val.trace = (q z.φ⁻¹).val.trace := by
  obtain ⟨D,hD,hG⟩ := traces E h
  obtain ⟨U,hU,hF⟩ := he
  obtain ⟨A,hA,hT⟩ := first E h'
  refine ⟨_,((above_finite (L:=K) hD).union hU).union hA,fun z hz ↦ ?_⟩
  obtain ⟨f,d,hd,hf,hn,hr⟩ := RelativeFrobenius.downstairs Z z
  obtain ⟨hu,ht⟩ := hG f (by rw [hf]; exact fun hx ↦ hz (.inl (.inl hx)))
  rw [hr t hu,ht,hT z (fun hx ↦ hz (.inr hx)),hf]
  rw [hf] at hn
  have hh := hF z.v (fun hx ↦ hz (.inl (.inr hx))) d hd hn
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  exact congrArg c.j (by simpa only [pow_one] using
    (TracePairing.powers_of_characteristic hh 1).symm)
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeakTwistTraces
section


/-! # Trace identities for finite twists at good places -/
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
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


def TwistGood (R R' : Satake.Data N n) (η : GK N →* ℂˣ) :=
  AtGood fun z : Frobenius N ↦ (R'.good z.v).val.charpoly =
    ((η z.φ⁻¹).val • (R.good z.v).val).charpoly

omit [CharZero V.D] [Fact p.Prime] in
theorem twisted (E : Arithmetic.{u}) (h : Realization W c t) (h' : Realization U' c r')
    (he : TwistGood R R' η) :
    AtGood fun z : Frobenius N ↦
      (twist t ((Units.map c.j.toMonoidHom).comp η) z.φ⁻¹).val.trace =
      (r' z.φ⁻¹).val.trace := by
  obtain ⟨D,hD,hG⟩ := AtGood.pair (AtGood.pair (first E h) (first E h')) he
  refine ⟨D,hD,fun z hz ↦ ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hG z hz
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  have ht := TracePairing.powers_of_characteristic h₃ 1
  rw [pow_one,pow_one,Matrix.trace_smul,smul_eq_mul] at ht
  change (c.j (η z.φ⁻¹).val • (t z.φ⁻¹).val).trace = _
  rw [Matrix.trace_smul,smul_eq_mul,h₁,h₂,ht,map_mul]
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RecoverRestriction
section




/-! # Identification of the restricted realization by Chebotarev and traces -/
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
set_option maxHeartbeats 360000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


omit [Fact p.Prime] in
theorem conjugate_restriction [IsGalois N K] (E : Arithmetic.{u}) (C : Chebotarev K)
    (Z : FieldView N K) (h : Realization W c t) (h' : Realization W' c q)
    (he : R.transfer S) :
    ∃ B : GL ι (Closure V.D), ∀ g, B * t (Z.emb g) * B⁻¹ = q g := by
  haveI := Completions.normal_range Z
  letI := Valued.mk' c.A.valuation
  obtain ⟨D,hD,hG⟩ := restricted E Z h h' he
  have hs : Semisimple (t.comp Z.emb).range :=
    NormalBaseChange.restrict_ss (r:=t) Z.emb h.semi
  have ht : Continuous fun g ↦ ((t.comp Z.emb) g).val.trace :=
    h.continuous.matrix_trace.comp Z.continuous
  have heq := dense_equality (f:=fun g ↦ ((t.comp Z.emb) g).val.trace)
    (g:=fun g ↦ (q g).val.trace) C ht h'.continuous.matrix_trace hD hG
  exact TraceCriterion.conjugate (ρ:=t.comp Z.emb) (τ:=q) hs h'.semi heq
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RecoverTwist
section


/-! # Global conjugacy after a finite twist, using good traces only -/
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
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


omit [Fact p.Prime] in
theorem conjugate_twist (E : Arithmetic.{u}) (C : Chebotarev N) (h : Realization W c t)
    (h' : Realization U' c r') (hc : IsLocallyConstant η) (he : TwistGood R R' η) :
    ∃ B : GL ι (Closure V.D), ∀ g,
      B * twist t ((Units.map c.j.toMonoidHom).comp η) g * B⁻¹ = r' g := by
  letI := Valued.mk' c.A.valuation
  let χ := (Units.map c.j.toMonoidHom).comp η
  obtain ⟨D,hD,hG⟩ := twisted E h h' he
  have ht : Continuous fun g ↦ (twist t χ g).val.trace := by
    have ha : Continuous fun g ↦ (χ g).val :=
      (hc.comp (fun u : ℂˣ ↦ c.j u.val)).continuous
    simp only [show ∀ g, (twist t χ g).val = (χ g).val • (t g).val from fun _ ↦ rfl,
      Matrix.trace_smul,smul_eq_mul]
    exact ha.mul h.continuous.matrix_trace
  have heq := dense_equality (f:=fun g ↦ (twist t χ g).val.trace)
    (g:=fun g ↦ (r' g).val.trace) C ht h'.continuous.matrix_trace hD hG
  exact TraceCriterion.conjugate (ρ:=twist t χ) (τ:=r') (twisted_semisimple h.semi χ) h'.semi heq
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CompleteRealization
section




/-! # Enough realization data to compare local parameters at every finite place -/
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
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


def AttachedAll {ι : Type u} [Fintype ι] [LinearOrder ι]
    (R : Satake.Data N (Fintype.card ι)) : Prop :=
  ∃ W : Weil R, ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
    (c : Coefficient.Comparison V.D), ∃ t : GK N →* GL ι (Closure V.D), Realization W c t

omit [NumberField N] in
theorem all_of_systems {b : Prop} (h : Systems (ι:=ι) W b) : AttachedAll R := by
  refine ⟨W,?_⟩
  intro p hp V hV c
  obtain ⟨t,ht,_⟩ := h V c
  exact ⟨t,ht⟩

theorem at_cm {C : Satake.Catalogue.{u}} {D : DefiniteCatalogue.{u}} (h : Families C D)
    (hR : C.polarized Q R) : AttachedAll R := by
  obtain ⟨W,h,_⟩ := h.cm Q R hR
  exact all_of_systems h

theorem at_real {C : Satake.Catalogue.{u}} {D : DefiniteCatalogue.{u}} (h : Families C D)
    (hr : Completions.RealBase N) (hR : C.real R) : AttachedAll R := by
  obtain ⟨W,h⟩ := h.real R hr hR
  exact all_of_systems h
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SemisimpleGoodComparison
section



/-! # Identifying two global bases by good Frobenius traces -/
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
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


variable {s : GK N →* GL ι (Closure V.D)}

structure AtUnramifiedPrimes (R : Satake.Data N (Fintype.card ι))
    (c : Coefficient.Comparison V.D) (s : GK N →* GL ι (Closure V.D)) : Prop where
  semi : Semisimple s.range
  continuous : letI := Valued.mk' c.A.valuation
               Continuous fun g ↦ (s g).val
  trace : AtGood fun z : Frobenius N ↦ (s z.φ⁻¹).val.trace = c.j (R.good z.v).val.trace

omit [Fact p.Prime] in
theorem AtUnramifiedPrimes.identify (E : Arithmetic.{u}) (hs : AtUnramifiedPrimes R c s)
    (ht : Realization W c t) : ∃ b : GL ι (Closure V.D), ∀ g, b * s g * b⁻¹ = t g := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨S₀,h₀,f₀⟩ := hs.trace
  obtain ⟨S₁,h₁,f₁⟩ := FromGood.traces E ht
  apply TraceCriterion.conjugate hs.semi ht.semi
  refine dense_equality (f:=fun g ↦ (s g).val.trace) (g:=fun g ↦ (t g).val.trace)
    (E.fields.split N) hs.continuous.matrix_trace ht.continuous.matrix_trace (h₀.union h₁) ?_
  intro z hz
  refine (f₀ z (fun e ↦ hz (.inl e))).trans ?_
  simpa only [pow_one] using ((f₁ z (fun e ↦ hz (.inr e))).2 1).symm

end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AllPlaceRestriction
section



/-! # Recovering inertia and monodromy at one place by an auxiliary comparison -/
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
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


theorem at_place [IsGalois N K] (E : Arithmetic.{u}) (C : Chebotarev K) (Z : FieldView N K)
    (a : AttachedAll R) (b : AttachedAll S) (h : R.transfer S)
    (v : Place K) (w : RootIdeal K) (hw : Above w v) :
    (∃ B : GL (Fin (Fintype.card ι)) ℂ, ∀ g : inertia w,
      S.finitePart.act v w hw g = B *
        R.finitePart.act _ _ (Z.above_below hw) (inertiaMap Z w g) * B⁻¹) ∧
      Satake.Transport (R.monodromy (Reduction.below N v)) (S.monodromy v) := by
  obtain ⟨p,hp,hv,V,hV⟩ := auxiliary.{u} (Primes.below v)
  haveI := hp
  haveI := hV
  obtain ⟨c⟩ := comparison_exists V.D
  obtain ⟨W,ha⟩ := a
  obtain ⟨W',hb⟩ := b
  obtain ⟨t,ht⟩ := ha V c
  obtain ⟨r,hr⟩ := hb V c
  have hv' : Primes.below (Reduction.below N v) ≠ p := by
    rw [below_ne,FieldView.residue_below,← below_ne]
    exact hv
  obtain ⟨B,hB⟩ := conjugate_restriction E C Z ht hr h
  obtain ⟨F⟩ := (ht.galois E).inertial _ hv' _ (Z.above_below hw)
  obtain ⟨D⟩ := (hr.galois E).inertial _ hv _ hw
  exact local_restriction (Z:=Z) F D (R.finitePart.lc _ _ _) (S.finitePart.lc _ _ _)
    ⟨_,W.nil _⟩ ⟨_,W'.nil _⟩ hB
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
