import CoreBatch10342
import CoreBatch10337
import CoreBatch10296
import CoreBatch10307
import CoreBatch10312
import CoreBatch10336
import CoreBatch00737
import CoreBatch10338
import CoreBatch10288
import CoreBatch10291
import CoreBatch10340


-- Positive.TameAuxiliary
section




/-! # Ordinary auxiliary induction from one split coefficient prime -/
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

open Isometries DiagonalOrbit
namespace CMIndices
variable (Y : CMIndices K ι) {R : RealParameters.{u}} {ψ : Y.σ.ker →* ℤ_[ℓ]ˣ}

omit [NumberField K] [LinearOrder ι] in
theorem transitive (a : Algebraic Y.σ Y.c Y.o ψ) (h : FullPlace K ℓ) (i : ι) :
    ∃ g ∈ (epsBar K ℓ).ker, Y.σ g Y.o = i := by
  obtain ⟨v,hv,l,hw,hs⟩ := h
  obtain ⟨g,hg⟩ := Y.orbit.transitive i
  obtain ⟨x,hx,he⟩ := hs (epsBar K ℓ g)
  have hx' := a.split v hv l hw x (inertia_le l hx)
  exact ⟨g*x⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel]),
    by rw [map_mul,map_inv,hx',inv_one,mul_one,hg]⟩

theorem source (s : Section Y.σ Y.c Y.o) (a : Algebraic Y.σ Y.c Y.o ψ)
    (h : FullPlace K ℓ) (recog : Recognition R) (hv : R.invariant)
    (hl : 2*(Fintype.card ι+1) ≤ ℓ) (he : Even (Fintype.card ι)) :
    InducedSource ℓ R (s.induce (reduceChar k ψ)) := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨Y.o⟩
  have h₁ := a.separation (k := k) s hl h
  have h₂ := s.moves (reduceChar k ψ) (Y.transitive a h)
  exact ⟨h₁,h₂,fun V ↦ after recog hv (by omega) he a s (cyclotomic h₁ h₂) V⟩

theorem build (a : Algebraic Y.σ Y.c Y.o ψ) (h : FullPlace K ℓ)
    (recog : Recognition R) (hv : R.invariant)
    (hl : 2*(Fintype.card ι+1) ≤ ℓ) (he : Even (Fintype.card ι)) :
    ∃ (r : GK K →* GL ι k) (B : GL ι k), Alternating r B
      (oddMultiplier ℓ (Fintype.card ι) K k) ∧ IsLocallyConstant r ∧ InducedSource ℓ R r := by
  haveI := top_group (K := K)
  obtain ⟨s⟩ := Y.orbit.exists_section
  obtain ⟨φ,hc⟩ := Y.infinity
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨Y.o⟩
  have hc' := (oddMultiplier.signed (p := ℓ) (K := K) (k := k) (by omega) he).2 φ Y.c hc
  exact ⟨s.induce (reduceChar k ψ),s.pairing _,s.alternating hc' a.paired,
    s.locally Y.openKer a.reduced,Y.source s a h recog hv hl he⟩

end CMIndices

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RealWithInducer
section



/-! # One algebraic character on the selected cyclic extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

open Isometries
variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {F : Type u} [Field F] [NumberField F] [Algebra F K] [CharP k p]
    {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {C : AlgebraicField F}


/-- A rank-one existence input. The algebraic character and the
auxiliary coefficient prime can be chosen together. -/
def Induction.Specializations.{a} : Prop :=
  ∀ {K ι : Type a} [Field K] [NumberField K] [Fintype ι], RealBase K →
    ∀ (Y : Induction.CMIndices K ι) (m B : ℕ), 0 < m →
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), B < ℓ ∧ m ∣ ℓ-1 ∧
      ∃ ψ : Y.σ.ker →* ℤ_[ℓ]ˣ, Induction.Algebraic Y.σ Y.c Y.o ψ

omit [CharP k p] [NumberField F] in
theorem RealSystems.combine (h : Induction.Recognition R) (hv : R.invariant)
    (H : RealSystems π ι A D) (hc : H.Locus R U Z) (hπ : Continuous π) (hZ : Z.Classifies)
    (hK : RealBase K) (hW : W.subfield.fieldRange ⊓ C = ⊥) (hl : 2*(Fintype.card ι+1) ≤ ℓ)
    (hne : p ≠ ℓ) (hm : ¬ p ∣ m) (f : k →+* ResidueField A.D)
    (he : Even (Fintype.card ι)) (Y₀ : Induction.CMIndices K ι) {ψ : Y₀.σ.ker →* ℤ_[ℓ]ˣ}
    (a : Induction.Algebraic Y₀.σ Y₀.c Y₀.o ψ) (hfull : Induction.FullPlace K ℓ) :
    SymplecticSystems p R U ι k C := by
  obtain ⟨r,B,hB,hr,hi⟩ := Y₀.build (k := ResidueField D.D) a hfull h hv hl he
  let Y : TwoSystems π ι A D :=
    ⟨H.t,H.J,H.t',H.J',r,B,H.first,H.second,hB,H.continuous,H.continuous',hr,H.full⟩
  exact .systems W hK hW hl hne hm A D f π hπ Z hZ Y hi hc


end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PencilFromCharacter
section


/-! # The real pencil from a single rank-one specialization and the geometric family -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

open Isometries
variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {F : Type u} [Field F] [NumberField F] [Algebra F K] [CharP k p]
    {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {C : AlgebraicField F}


set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

theorem pencil_from_character (a : RationalInertia.{u}) (h : Induction.Specializations.{u})
    (r : Induction.Recognition R) (hv : R.invariant) (g : RealSheaves R U) :
    EvenPencils R U := by
  intro p hp hodd F _ _ hF ι k _ _ _ _ _ hn he C hc _
  letI := Fintype.ofFinite k
  obtain ⟨b,_,hb⟩ := FiniteField.card k p
  obtain ⟨B,hB⟩ := (FieldView.identity F).quiet_bound hc
  have hb' : 0 < 2*b.val := Nat.mul_pos (by decide) b.property
  obtain ⟨m,hm,h₀,h₁⟩ := Dwork.Primitive.multiple hp.out.one_lt hb'
    (B + Fintype.card ι + p + 2)
  haveI : Fact m.Prime := ⟨hm⟩
  obtain ⟨K,_,_,_,W,hK,hw,hW⟩ := real_avoid (m := m) hF a hB (by omega) (by omega)
  obtain ⟨Y⟩ := Induction.choose_indices a hK hn he
  obtain ⟨B',hB'⟩ := Induction.place_bound a K
  obtain ⟨ℓ,_,hl,hm',ψ,hψ⟩ := h hK Y m (B' + p + 2*(Fintype.card ι+1)) hm.pos
  have hplace := hB' ℓ (by omega)
  have hp' : 2 < p := lt_of_le_of_ne hp.out.two_le hodd.symm
  have hpm : ¬ p ∣ m := by
    intro hd
    rcases (Nat.dvd_prime hm).mp hd with h|h <;> omega
  have hℓ : p ≠ ℓ := by omega
  have h' := g hp' (ℓ := ℓ) (by omega) hℓ (by omega) (by omega) hpm hm' hn he hK hw
  cases h' with
  | systems A D hA π hπ Z hZ H hc' =>
    have hk : Nat.card k = p^b.val := Nat.card_eq_fintype_card.trans hb
    obtain ⟨f⟩ := coefficient_inclusion hk hA h₁
    exact H.combine r hv hc' hπ hZ hK hW (by omega) hℓ hpm f he Y hψ hplace

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.InducerFromIdeles
section



/-! # Choosing the algebraic character and the auxiliary prime together -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

theorem specializations_from_ideles (hr : ReciprocityLaws.{u}) (hs : EmbeddedPrimes) :
    Specializations.{u} := by
  intro K ι _ _ _ hK Y m b hm
  letI := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨T⟩ := realization (H := Y.σ.ker) (Y.openKer.isOpen_fiber 1)
  obtain ⟨J,hJ,hj⟩ := orbit_conjugation (Y := Y) T.image hK
  obtain ⟨F,_,_,_,hF⟩ := real_part (orbit_nonreal (Y := Y) T.image hK) hJ
  obtain ⟨a,hl,ha⟩ := infinity_weights (Y := Y) T.image hj
  obtain ⟨e,_⟩ := Y.orbit.half_orbit
  have he := Fintype.card_congr e
  rw [Fintype.card_sum] at he
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨Y.o⟩
  let n := Fintype.card ι - 1
  have hn : Odd n := by
    refine ⟨Fintype.card {i : ι // i < Y.σ Y.c i} - 1,?_⟩
    unfold n
    omega
  exact avatar_prime hr hs hF T.image hj (fun τ ↦ by
    have := ha τ
    unfold n
    omega) hn (Nat.sub_add_cancel hpos) hl m b hm

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ReadinessAtChosenField
section




/-! # The prescribed field and all scalar systems satisfy the local level conditions -/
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

namespace LocalData
variable {e H} (w : e.LocalData H b l)


open AtCoefficient Completions SinglePlace Primes.Marking.Ambient.Projection
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {χ : GK A →* s.R.Dˣ} {U₀ : OpenNormalSubgroup (GK L)} {j t : ℕ}
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 780000

omit [NumberField M] in
theorem ready (w : e.LocalData H b b₁.l) (L₀ : LocalLaws.{u}) (f : w.FramesAt b₁.ring)
    (hc : CharacterBounds N p b) (ho : Specification R U₀ a.d p t j b b₁.l)
    (h₁ : 2 * b₁.l ≤ b)
    (h₂ : BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b)
    (he : ∀ g : cmGroup (result Y e.base), χ g.val = r.ξ (e.downTo g)) :
    DefiniteCatalogue.Ready (w.atSystem E f hc).S₀ (w.central_weights E r f hc)
      (w.all_scalars E r f hc L₀ ho) b₁.ring χ where
  degree i := w.site.degree i
  bound := ⟨j,fun i ↦ ho.upper _ (X₁.primes i).property
    ((not_iff_not.mp below_ne).mpr (is_over_prime i)),h₂⟩
  roots i := ho.roots _ (X₁.primes i).property _ (X₁.above i)
  depth _ := h₁
  shifted i x := (he (positivePlaces H i x)).symm
  inverse _ _ := rfl


end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.MatricesFromCatalogue
section




/-! # Using one definite spectrum in both residue characteristics -/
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

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000

omit [NumberField M] in
theorem Centered.matrices_of_catalogue {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    {L₀ : LocalLaws.{u}} (hy : Y.Standard) (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (D₀ : DefiniteCatalogue.{u}) (hL : D₀.levels E) (hd₀ : D₀.descends) (hr : D₀.realizes Φ) : r.Matrices E L₀ := by
  intro C a H
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  have hcm : CyclicTower.CM Q := ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩
  obtain ⟨T₀,hT⟩ := h₁ Q b₁.ring _ hcm r.auto
  obtain ⟨W,hW,hw⟩ := T₀.uniform (E.fields.conjugate N) H
  refine ⟨W,hW,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f
  obtain ⟨u,ha⟩ := w.admissible E
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨T',hπ,hq⟩ := Φ.soluble E h₂ s.steinberg (θ := r.ξ⁻¹) hcm
    ⟨ha.real,ha.complex,ha.degree⟩ hd.steps e.commutes hT
  have ht := fun v hv ↦ WeilSpectrum.trivial_at (ι := Rows (D.JAny × Fin n) O) hw
    hu e.commutes hd.small hq (v := v) hv
  obtain ⟨χ,hn,he⟩ := e.compatible hy r
  letI : DecidableEq (w.atSystem E f hc).X.WeightIndex := Classical.decEq _
  have hh := w.ready E L₀ f hc hd.toSpecification hd.old_depth hs he
  obtain ⟨B,hB,hN⟩ := D₀.matrices E hL hd₀ hr (u:=u) (Y.positive_field e.base) ha
    (Selected.covers (a:=a)) H₁ hn w.params hh hπ (e.outside hn he) ht
    (w.beforeTwist E f hc he)
  exact ⟨B,inferInstance,hB,hN⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AnOrdinaryWindowAndOnePacketOnTheOriginalField
section



/-! # The two choices before specifying local completions -/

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

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace SinglePlace.BaseChange AtCoefficient
open Primes.Marking.Ambient.Projection
variable {A₀ : SinglePlace.Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {Ψ : SinglePlace.BaseChange.Packets.{u}} {J₁ : DefiniteCatalogue.{u}}
set_option maxHeartbeats 9200000
omit [NumberField M] in
theorem Centered.common_precision (E : Arithmetic.{u}) (r : Centered A₀ b₁)
    (h : (Ψ.spectrum A₀).lift) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ (T₀ : WeilInertia N (Fintype.card (Rows (D.JAny × Fin n) O)))
        (H : OpenNormalSubgroup (GK N)),
      (Ψ.spectrum A₀).occurs Q b₁.ring (Dwork.Correction.twist s.r r.ξ⁻¹) T₀ ∧
      ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn b₁.ring s.r w H := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨T₀,ht⟩ := h Q b₁.ring _ ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩ r.auto
  obtain ⟨H,hh⟩ := b₁.potential.uniform (E.fields.conjugate N)
  exact ⟨T₀,H,ht,hh⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PeriodFunctorInAnotherBasis
section


/-! # Transport of the inverse period functor under a linear isomorphism -/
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



namespace Ambient.Inverse
variable {Y : Ambient κ B ν Φ} {r' : G →* Matrix ι ι F}
    (T : Inverse Y M θ r L) (e : (ι → F) ≃ₗ[F] (ι → F))
    (he : ∀ g x, e (r g *ᵥ x) = r' g *ᵥ e x)


def changed (T : Inverse Y M θ r L) (e : (ι → F) ≃ₗ[F] (ι → F))
    (he : ∀ g x, e (r g *ᵥ x) = r' g *ᵥ e x) : Inverse Y M θ r' L where
  image C a b := (T.image C a b).map e.toLinearMap
  rank C a b := by
    rw [T.rank C a b,(e.submoduleMap _).finrank_eq]
  stable C a b := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,T.stable C a b g x hx,he g x⟩
  mono _ _ _ _ _ _ h := Submodule.map_mono (T.mono _ _ _ _ _ _ h)
  line C a b D f g U W z τ m δ hc hd hz hs := by
    apply T.line C a b D f g U W z τ m δ hc hd hz
    intro t x hx
    have ht := hs t (e x) (Submodule.mem_map_of_mem hx)
    rw [← he,← map_smul,← map_sub] at ht
    simpa only [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply] using ht

end Ambient.Inverse

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TransportSteinbergPeriods
section



/-! # Independence of the Steinberg comparison from the chosen global basis -/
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


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}



omit [NumberField N] [TopologicalSpace E] in
theorem intertwines {s' : GK N →* GL ι E}
    (b : GL ι E) (h : ∀ g, b * s g * b⁻¹ = s' g) (w : RootIdeal N) :
    ∃ e : (ι → E) ≃ₗ[E] (ι → E),
      ∀ g x, e (localMatrix w s g *ᵥ x) = localMatrix w s' g *ᵥ e x := by
  refine ⟨(Matrix.GeneralLinearGroup.toLin b).toLinearEquiv,?_⟩
  intro g x
  change b.val *ᵥ ((s g.val).val *ᵥ x) = (s' g.val).val *ᵥ (b.val *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec]
  exact congrArg (fun p : GL ι E ↦ p.val *ᵥ x) (mul_inv_eq_iff_eq_mul.mp (h g.val))

omit [NumberField N] [TopologicalSpace E] in
theorem AtPrime.rebase {s' : GK N →* GL ι E}
    (d : AtPrime j s v w) (b : GL ι E) (h : ∀ g, b * s g * b⁻¹ = s' g) :
    Nonempty (AtPrime j s' v w) := by
  obtain ⟨e,he⟩ := intertwines b h w
  exact ⟨{ d with realize := d.realize.changed e he }⟩

end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SeparateGaloisComparisons
section




/-! # Comparison at one coefficient place without a common global realization -/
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

def AwayFromCoefficient (W : Weil R) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
    (c : Coefficient.Comparison V.D),
    ∃ t : GK N →* GL ι (Closure V.D), Realization W c t

/-- Only one prime at a time. Its period comparison need not use the
global basis chosen to express the inertia formula at the other primes. -/
def PeriodAtOnePrime (R : Satake.Data N (Fintype.card ι)) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
    (c : Coefficient.Comparison V.D) (κ : ℤ_[p] →+* V.D), 2 ≤ Fintype.card ι →
      ∀ v : atPrime N p, R.monodromy v.val ^ (Fintype.card ι - 1) ≠ 0 →
        ∀ w, Above w v.val → ∃ s : GK N →* GL ι (Closure V.D),
          AtUnramifiedPrimes R c s ∧
          Nonempty (Steinberg.AtPrime ((base V).comp ((inc V).comp κ)) s v.val w)

theorem join_comparisons (E : Arithmetic.{u}) {csd : Prop}
    (ha : AwayFromCoefficient (ι:=ι) W)
    (hp : csd → PeriodAtOnePrime (ι:=ι) R) : AmbientSystems (ι:=ι) W csd := by
  intro p _ V _ c
  obtain ⟨t,ht⟩ := ha V c
  refine ⟨t,ht,?_⟩
  intro h hR κ hn v w hw
  obtain ⟨s,hs,⟨D⟩⟩ := hp h V c κ hn v
    ((hR v.val v.prop).2 _ (Nat.sub_lt R.positive Nat.one_pos)) w hw
  obtain ⟨b,hb⟩ := hs.identify E ht
  exact D.rebase b hb

end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ClassPacketIdentification
section


/-! # Uniqueness of the conjugate self-duality test for a given packet -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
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

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


theorem unique_conjugation {s t : N ≃ₐ[ℚ] N} (hs : ActsAsConjugation s)
    (ht : ActsAsConjugation t) : s = t := by
  let f : N →+* ℂ := Classical.choice inferInstance
  ext z
  exact f.injective ((hs f z).trans (ht f z).symm)

theorem identify (h : Theorems Y.space) : Identification Y.space Y.packets where
  real := by
    rintro N _ _ n _ _ ⟨_,π,_,hd,rfl⟩
    exact ⟨π,(Y.classes N n).records π,hd⟩
  polarized := by
    rintro L N _ _ _ _ _ n _ _ _ ⟨_,π,_,_,rfl⟩
    exact ⟨π,(Y.classes N n).records π⟩
  conjugate := by
    rintro L N _ _ _ _ _ n Q R s _ hs ⟨_,π,_,_,rfl⟩
    constructor
    · rintro ⟨σ,he,hd⟩
      exact ⟨σ,he ▸ (Y.classes N n).records σ,hd s hs⟩
    · rintro ⟨σ,hσ,hd⟩
      have e : σ = π := Cuspidal.unique (h.strong N n) hσ ((Y.classes N n).records π)
      subst σ
      refine ⟨π,rfl,fun t ht ↦ ?_⟩
      rw [unique_conjugation ht hs]
      exact hd

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexWeilTable
section



/-! # The normalized Weil parameters of a cuspidal class -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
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

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


open DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators
variable {U : DefiniteCatalogue.{u}}

def ConjugateSelfDual (π : (Y.classes N n).Rep) : Prop :=
  ∀ s, ActsAsConjugation s →
    (Y.classes N n).move s π = (Y.classes N n).dual π

/-- All local parameters are attached to the original complex class,
independently of the coefficient prime and of the unitary group. -/
structure WeilTable where
  values : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ}
    (π : (Y.classes N n).Rep), Weil ((Y.classes N n).parameter π)

theorem class_csd (h : Theorems Y.space) (Q : FieldView L N) (π : (Y.classes N n).Rep) :
    Y.packets.csd Q ((Y.classes N n).parameter π) ↔ Y.ConjugateSelfDual π := by
  constructor
  · rintro ⟨σ,he,hd⟩
    have ht : σ = π := Cuspidal.unique (h.strong N n)
      ((Y.classes N n).records σ) (he.symm ▸ (Y.classes N n).records π)
    exact ht ▸ hd
  exact fun hπ ↦ ⟨π,rfl,hπ⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AttachmentsToClasses
section



/-! # Separate local-global theorems for actual cuspidal classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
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

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


open DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators
variable {U : DefiniteCatalogue.{u}}

/-- BLGGT, Theorem 2.1.1, on self-dual classes over totally real
fields and polarized classes over CM fields. The last input concerns
one place over the coefficient prime for a conjugate self-dual class. -/
structure Comparisons (P : Y.WeilTable) : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.classes N (Fintype.card ι)).Rep),
    RealBase N → (Y.classes N _).weightZero π → π = (Y.classes N _).dual π →
    AwayFromCoefficient (ι:=ι) (P.values π)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.polar Q π →
    AwayFromCoefficient (ι:=ι) (P.values π)
  periods : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.ConjugateSelfDual π →
    PeriodAtOnePrime (ι:=ι) ((Y.classes N _).parameter π)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LinearComponentsOfAClass
section



/-! # One linear class and its complex local components over the real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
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

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


open DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators
variable {U : DefiniteCatalogue.{u}}

variable {Y} {P : Y.WeilTable} {D : Definite Q (Fintype.card ι)}
    {M : SplitComponents ι D} {σ : D.linear}
    {π : (Y.classes N (Fintype.card ι)).Rep}

/-- A finite place of the real field records all factors above it.
The value at a spherical place is given in the unitary normalization. -/
structure LinearComponents (P : Y.WeilTable)
    (π : (Y.classes N (Fintype.card ι)).Rep) (M : SplitComponents ι D)
    (σ : D.linear) : Prop where
  cusp : D.RACSDC σ
  weight : D.weightAt σ = D.unit
  unramified : ∀ v, D.unramified v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v → UnramifiedParameter ((Y.classes N _).parameter π) y
  principal : ∀ v, M.iwahori v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v → ∀ w hw, ((Y.classes N _).parameter π).finitePart.act y w hw = 1
  special : ∀ v, M.steinberg v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v →
      (∀ w hw, ((Y.classes N _).parameter π).finitePart.act y w hw = 1) ∧
        SingleString ((Y.classes N _).parameter π) y
  roots : ∀ (z : Frobenius L) (f : Frobenius N),
    UnramifiedParameter ((Y.classes N _).parameter π) f.v →
    f.w = Q.transfer z.w → Reduction.below L f.v = z.v → Primes.norm f.v = Primes.norm z.v →
      ((P.values π).Φ f).charpoly = ∏ i, (Polynomial.X - Polynomial.C
        (((Real.sqrt (Primes.norm z.v) : ℝ) : ℂ) ^ (Fintype.card ι - 1) *
          M.roots z (D.atPlace σ z.v) i))

theorem LinearComponents.local_tests (h : LinearComponents P π M σ) :
    (ops (P.values π)).LocalLanglands M σ where
  spherical v := by
    rw [h.unramified]
    exact forall_congr' fun y ↦ forall_congr' fun _ ↦ (spherical_criterion _ _).symm
  iwahori v := h.principal v
  steinberg v := by
    rw [h.special]
    exact ⟨fun hs ↦ ⟨fun y hy ↦ (hs y hy).1,
      fun y hy ↦ (full_criterion _ _).mpr (hs y hy).2⟩,
      fun hs y hy ↦ ⟨hs.1 y hy,(full_criterion _ _).mp (hs.2 y hy)⟩⟩
  satake z f hs hw hy hn := by
    rw [LocalComparison.Common.normalized_polynomial,hn]
    exact h.roots z f ((spherical_criterion _ _).mp hs) hw hy hn

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
