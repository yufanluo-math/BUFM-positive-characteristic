import CoreBatch10289
import CoreBatch10255
import CoreBatch10261
import CoreBatch10285
import CoreBatch10278
import CoreBatch10284
import Positive.CountsDegreeOne
import CoreBatch10292
import CoreBatch00293
import CoreBatch00191


-- Positive.InductionAfterRestriction
section


/-! # Ordinary automorphy of the residual induction after the chosen extension -/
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

variable {R : RealParameters.{u}}

theorem after (recog : Recognition R) (hv : R.invariant) (hl : 2 < ℓ)
    (he : Even (Fintype.card ι)) (a : Algebraic σ c o θ) (s : Section σ c o)
    (hs : CyclotomicSimple ℓ (s.induce (reduceChar k θ))) (V : FieldView K L)
    (hr : RealBase L) (h : SameValues ℓ (s.induce (reduceChar k θ)) V) :
    R.residual (ℓ := ℓ) ((s.induce (reduceChar k θ)).comp V.emb) := by
  obtain ⟨φ,hc⟩ := a.infinity
  obtain ⟨d,ψ,hd,hc'⟩ := V.choose_lift hc hr
  obtain ⟨t⟩ := (s.orbit.restrict hd.square hc' (Section.preserves h)).exists_section
  have hrange := Section.range (s := s) (j := V.emb) (η := reduceChar k θ) (fun g ↦ by
    obtain ⟨x,hx,_⟩ := h g
    exact ⟨x,hx⟩)
  have ht := a.over V ⟨ψ,hd⟩ hc' hrange
  exact hv (recog t hr hl he ht (rebased t hs h)) (change s t (reduceChar k θ))
    (fun x ↦ intertwine s t _ x)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.WildCharacter
section


/-! # A wild character stays nonquadratic after reduction at a different prime -/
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

variable {q m : ℕ} {z : ℤ_[ℓ]ˣ}
omit [Finite k]

theorem survives (hq : q.Prime) (hne : ℓ ≠ q) (hz : z ≠ 1) (ht : z^(q^m) = 1) :
    red ℓ k z ≠ 1 := by
  intro he
  have hi : z.val ≠ 1 := fun h ↦ hz (Units.ext h)
  have hp : z.val ^ (q^m) = 1 := by rw [← Units.val_pow_eq_pow_val,ht,Units.val_one]
  have hs : ∑ i ∈ Finset.range (q^m), z.val^i = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z.val _).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr hi)
  let f := (ZMod.castHom (show ℓ ∣ ℓ^1 by simp) k).comp (toZModPow 1)
  have hh : f z.val = 1 := congrArg Units.val he
  have h := congrArg f hs
  simp only [map_sum,map_pow,hh,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,map_zero] at h
  have hd := (Fact.out : ℓ.Prime).dvd_of_dvd_pow ((CharP.cast_eq_zero_iff k ℓ _).mp h)
  exact hne ((Nat.dvd_prime hq).mp hd |>.resolve_left (Fact.out : ℓ.Prime).ne_one)

theorem nonquadratic (hq : q.Prime) (h₂ : 2 < q) (hne : ℓ ≠ q)
    (hz : z ≠ 1) (ht : z^(q^m) = 1) : red ℓ k z * red ℓ k z ≠ 1 := by
  have hv : z^2 ≠ 1 := by
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    have ho := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
      (fun h ↦ hz (orderOf_eq_one_iff.mp h))
    have hb := orderOf_dvd_of_pow_eq_one ht
    rw [ho] at hb
    have h := (Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow hb)
    omega
  rw [← pow_two,← map_pow]
  exact survives hq hne hv (by rw [← pow_mul,mul_comm,pow_mul,ht,one_pow])

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.WildSource
section



/-! # Input over the inducing field before choosing the residual representation -/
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

/-- The wild inertia hypothesis in the character construction. Only
the conjugation action on this one element is needed. -/
structure Wild (c : GK K) (θ : σ.ker →* ℤ_[ℓ]ˣ) (u : σ.ker) : Prop where
  trivial : epsilon K ℓ u.val = 1
  nontrivial : θ u ≠ 1
  wild : ∃ q m : ℕ, q.Prime ∧ 2 < q ∧ ℓ ≠ q ∧ θ u ^ (q^m) = 1
  support : ∀ (g : GK K) (x : σ.ker), x.val = g⁻¹ * u.val * g →
    σ g ≠ 1 → σ g ≠ σ c → θ x = 1

structure Character (ℓ : ℕ) [Fact ℓ.Prime] (K ι : Type u) [Field K] [Fintype ι] where
  σ : GK K →* Equiv.Perm ι
  c : GK K
  o : ι
  orbit : Orbit σ c o
  θ : σ.ker →* ℤ_[ℓ]ˣ
  data : Algebraic σ c o θ
  wild : ∃ u, Wild c θ u
  disjoint : ∀ g : GK K, ∃ x : σ.ker, epsBar K ℓ x.val = epsBar K ℓ g

omit [NumberField K] [Fintype ι] [LinearOrder ι] [Finite k] in
theorem Wild.test {u : σ.ker} (w : Wild c θ u) : SplitTest c (reduceChar k θ) u := by
  obtain ⟨q,m,hq,h₂,hne,ht⟩ := w.wild
  refine ⟨nonquadratic hq h₂ hne w.nontrivial ht,?_⟩
  intro g x he hn
  by_contra! h
  exact hn (by rw [reduceChar,MonoidHom.comp_apply,w.support _ _ he h.1 h.2,map_one])

namespace Character
variable (W : Character ℓ K ι)

omit [NumberField K] [LinearOrder ι] in
theorem transitive (i : ι) : ∃ g ∈ (epsBar K ℓ).ker, W.σ g W.o = i := by
  obtain ⟨g,hg⟩ := W.orbit.transitive i
  obtain ⟨x,hx⟩ := W.disjoint g
  exact ⟨g*x.val⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hx,mul_inv_cancel]),
    by rw [map_mul,map_inv,MonoidHom.mem_ker.mp x.prop,inv_one,mul_one,hg]⟩

end Character

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FromWildSource
section


/-! # The induced auxiliary representation, its form and its ordinary recognition -/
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

open DiagonalOrbit Isometries
namespace Character
variable (W : Character ℓ K ι) {R : RealParameters.{u}}

theorem source (s : Section W.σ W.c W.o) (recog : Recognition R) (hv : R.invariant)
    (hl : 2 < ℓ) (he : Even (Fintype.card ι)) :
    InducedSource ℓ R (s.induce (reduceChar k W.θ)) := by
  obtain ⟨u,hu⟩ := W.wild
  have hp : oddMultiplier ℓ (Fintype.card ι) K k u.val = 1 := by
    change red ℓ k (epsilon K ℓ u.val) ^ ((1:ℤ) - Fintype.card ι) = _
    rw [hu.trivial,map_one,one_zpow]
  have hi : u.val ∈ (epsBar K ℓ).ker := by
    apply MonoidHom.mem_ker.mpr
    rw [epsBar,MonoidHom.comp_apply,hu.trivial,map_one]
  have h₁ := s.separate hu.test hp W.data.paired hi
  have h₂ := s.moves (reduceChar k W.θ) W.transitive
  exact ⟨h₁,h₂,fun V ↦ after recog hv hl he W.data s (cyclotomic h₁ h₂) V⟩

include W in
theorem build (recog : Recognition R) (hv : R.invariant) (hl : 2 < ℓ)
    (he : Even (Fintype.card ι)) :
    ∃ (r : GK K →* GL ι k) (B : GL ι k), Alternating r B
      (oddMultiplier ℓ (Fintype.card ι) K k) ∧ IsLocallyConstant r ∧ InducedSource ℓ R r := by
  haveI := top_group (K := K)
  obtain ⟨s⟩ := W.orbit.exists_section
  obtain ⟨φ,hc⟩ := W.data.infinity
  have h := (oddMultiplier.signed (p := ℓ) (K := K) (k := k) (by omega) he).2 φ W.c hc
  refine ⟨s.induce (reduceChar k W.θ),s.pairing _,s.alternating h W.data.paired,
    s.locally W.data.openKer W.data.reduced, W.source s recog hv hl he⟩

end Character

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RealPencilSystems
section


/-! # Odd-prime local systems before inserting a monomial representation -/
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


structure RealSystems (π : Γ →* GK K) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ) where
  t : Γ →* GL ι (ResidueField A.D)
  J : GL ι (ResidueField A.D)
  t' : Γ →* GL ι (ResidueField D.D)
  J' : GL ι (ResidueField D.D)
  first : Alternating t J ((oddMultiplier p (Fintype.card ι) K (ResidueField A.D)).comp π)
  second : Alternating t' J' ((oddMultiplier ℓ (Fintype.card ι) K (ResidueField D.D)).comp π)
  continuous : IsLocallyConstant t
  continuous' : IsLocallyConstant t'
  full : Full π t J t' J'

def RealSystems.Locus (H : RealSystems π ι A D) (R : RealParameters.{u}) (U : Parameters.{u})
    (Z : LinePaths π m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (∀ v : Place L, Primes.below v = ℓ → Small v x 1) →
      Nonempty (RealPencil R U A D (H.t ∘ Z.path V x hx) H.J (H.t' ∘ Z.path V x hx) m x)

omit [CharP k p] [NumberField F] in
theorem RealSystems.assemble (h : Induction.Recognition R) (hv : R.invariant)
    (H : RealSystems π ι A D) (hc : H.Locus R U Z) (hπ : Continuous π) (hZ : Z.Classifies)
    (hK : RealBase K) (hW : W.subfield.fieldRange ⊓ C = ⊥) (hl : 2*(Fintype.card ι+1) ≤ ℓ)
    (hne : p ≠ ℓ) (hm : ¬ p ∣ m) (f : k →+* ResidueField A.D)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι) (a : Induction.Character ℓ K ι) :
    SymplecticSystems p R U ι k C := by
  obtain ⟨r,B,hB,hr,hi⟩ := a.build (k := ResidueField D.D) h hv (by omega) he
  let Y : TwoSystems π ι A D :=
    ⟨H.t,H.J,H.t',H.J',r,B,H.first,H.second,hB,H.continuous,H.continuous',hr,H.full⟩
  exact .systems W hK hW hl hne hm A D f π hπ Z hZ Y hi hc

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticShift
section




/-! # Reduction of the integral Tate shift for even-dimensional pencils -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

omit [NumberField K] in
theorem reduce_power (n : ℕ) (κ : ℤ_[p] →+* V.D) (x : GK K) :
    Units.map (residue V.D).toMonoidHom (cyclicPower K κ ((n:ℤ)-1) x) =
    oddMultiplier p n K (ResidueField V.D) x := by
  let t := ZMod.castHom (show p ∣ p^1 by simp) (ResidueField V.D)
  have h : ringChar (ResidueField V.D) ∣ p^1 := by rw [ringChar.eq _ p,pow_one]
  rw [cyclic_power_value,map_zpow]
  change _ = (Units.map t.toMonoidHom (digit K p x)) ^ ((1:ℤ)-n)
  exact congrArg (fun a : (ResidueField V.D)ˣ ↦ a ^ ((1:ℤ)-n))
    (Units.ext (Coefficient.finite_scalar h ((residue V.D).comp κ)
      (t.comp (PadicInt.toZModPow 1)) (epsilon K p x).val))

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.AlternatingLocalSystem
section


/-! # Integral alternating systems on the parameter curve -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

structure Sheaf (π : Γ →* GK K) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (V : Curves.Valuation.{u} p) where
  κ : ℤ_[p] →+* V.D
  t : Γ →* GL ι V.D
  J : GL ι V.D
  skew : J.valᵀ = -J.val
  form : ∀ g, (t g).valᵀ * J.val * (t g).val =
    (cyclicPower K κ ((Fintype.card ι : ℤ)-1) (π g)).val • J.val
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (t g).val

namespace Sheaf
variable (S : Sheaf π ι V)

abbrev bar := (GeneralLinearGroup.map (residue V.D)).comp S.t
abbrev matrix := GeneralLinearGroup.map (residue V.D) S.J

omit [NumberField K] in
theorem alternating : Alternating S.bar S.matrix
    ((oddMultiplier p (Fintype.card ι) K (ResidueField V.D)).comp π) := by
  let f := residue V.D
  constructor
  · change (f.mapMatrix S.J.val)ᵀ = -f.mapMatrix S.J.val
    rw [← map_neg,← S.skew]
    rfl
  · intro x
    change f.mapMatrix ((S.t x).valᵀ) * f.mapMatrix S.J.val * f.mapMatrix (S.t x).val =
      (oddMultiplier p (Fintype.card ι) K (ResidueField V.D) (π x)).val • f.mapMatrix S.J.val
    rw [← reduce_power _ S.κ,← map_mul,← map_mul,S.form]
    ext i j
    exact map_mul f _ _

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.AlternatingFibre
section


/-! # Continuity, reduction and the integral pairing after restriction to a point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
    (Q : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

omit [NumberField K] in
theorem locally : IsLocallyConstant S.bar := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(S.continuous 1).eventually_eq x] with y hy
  let f := Ideal.Quotient.factor (show maximalIdeal V.D ^ 1 ≤ maximalIdeal V.D by simp)
  exact Units.ext (congrArg f.mapMatrix hy)

def specialized := S.t.comp (Z.path Q x hx)

omit [NumberField K] in
theorem levels (n : ℕ) : IsLocallyConstant (modLevel (S.specialized Z Q x hx) n) :=
  (S.continuous n).comp_continuous (Z.continuous Q x hx)

theorem integral : IntegralSimilitude S.κ (S.specialized Z Q x hx) S.J := by
  intro g
  change (S.t (Z.path Q x hx g)).valᵀ * S.J.val * (S.t (Z.path Q x hx g)).val = _
  rw [S.form,Z.square,power_pull]

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.AlternatingFibreData
section





/-! # The three local and comparison inputs for the real Dwork family -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
    (Q : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

open RelativeFrobenius Coefficient
variable [CharZero V.D] [CharZero W.D]

abbrev world (V : Curves.Valuation p) := Closure V.D
abbrev embed := (base V).comp ((inc V).comp S.κ)
abbrev avatar := scalarExtension (base V) (S.specialized Z Q x hx)

def numerical (R : RealParameters.{u}) (j : world V ≃+* world W) : Prop :=
  R.ordinary S'.embed (RingHom.id (world W)) (S'.avatar Z Q x hx) ∧
    OddBoundary m ℓ x (S'.avatar Z Q x hx) ∧
    Counts (base V) j.toRingHom (base W) (RingHom.id (world W))
      (S.specialized Z Q x hx) (S'.specialized Z Q x hx)

variable {S S' Z Q x hx} {j : world V ≃+* world W}
omit [CharZero V.D] in
theorem ordinary (h : S.numerical S' Z Q x hx R j) :
    OrdinaryLattice R S'.κ (base W) (RingHom.id (world W)) (S'.specialized Z Q x hx) S'.J :=
  ⟨S'.integral Z Q x hx,S'.skew,S'.levels Z Q x hx,h.2.2.finite.2,h.1⟩

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealFibreFromSheaves
section



/-! # Recovering the real arithmetic fibre with its actual polarized lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
    (Q : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

open RelativeFrobenius Coefficient
variable [CharZero V.D] [CharZero W.D]

variable {S S' Z Q x hx} {j : world V ≃+* world W}

def pencil (h : S.numerical S' Z Q x hx R j)
    (C : Coefficient.Comparison V.D)
    (hc : letI := Valued.mk' C.A.valuation
      U.coefficients S.embed j.toRingHom) :
    RealPencil R U V W (S.bar ∘ Z.path Q x hx) S.matrix (S'.bar ∘ Z.path Q x hx) m x := by
  letI := Valued.mk' C.A.valuation
  exact {
    E := world V
    E' := world W
    Ω := world W
    κ := S.κ
    b := base V
    j := j.toRingHom
    adic := Coefficient.adic C
    coefficients := hc
    w := S.specialized Z Q x hx
    B := S.J
    integral := S.integral Z Q x hx
    skew := S.skew
    levels := S.levels Z Q x hx
    first := fun _ ↦ rfl
    matrix := rfl
    κ' := S'.κ
    b' := base W
    j' := RingHom.id _
    w' := S'.specialized Z Q x hx
    B' := S'.J
    auxiliary := ordinary h
    second := fun _ ↦ rfl
    boundary := h.2.1
    counts := h.2.2.basic }

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.ComparisonOnRealLine
section


/-! # The two coefficient embeddings are fixed on the entire real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
    (Q : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

open RelativeFrobenius Coefficient
variable [CharZero V.D] [CharZero W.D]

def systems (h : Full π S.bar S.matrix S'.bar S'.matrix) : RealSystems π ι V W :=
  ⟨S.bar,S.matrix,S'.bar,S'.matrix,S.alternating,S'.alternating,S.locally,S'.locally,h⟩

structure OnLine (R : RealParameters.{u}) (U : Parameters.{u}) where
  C : Coefficient.Comparison V.D
  j : world V ≃+* world W
  coefficients : letI := Valued.mk' C.A.valuation
    U.coefficients S.embed j.toRingHom
  all_points : ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    (∀ v : Place F, Primes.below v = ℓ → Small v a 1) →
      S.numerical S' Z Y a ha R j

variable {S S' Z}
theorem OnLine.locus (h : S.OnLine S' Z R U) (hfull : Full π S.bar S.matrix S'.bar S'.matrix) :
    (S.systems S' hfull).Locus R U Z :=
  fun Y hr a ha ht ↦ ⟨pencil (h.all_points Y hr a ha ht) h.C h.coefficients⟩

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.ComparisonForAllRealPoints
section





/-! # A single comparison on the real line -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
    (Q : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

open RelativeFrobenius Coefficient
variable [CharZero V.D] [CharZero W.D]

def localData (R : RealParameters.{u}) (u : (world V)ˣ) (v : (world W)ˣ) : Prop :=
  R.ordinary S'.embed (RingHom.id (world W)) (S'.avatar Z Q x hx) ∧
    OddBoundary m ℓ x (S'.avatar Z Q x hx) ∧
    FixedReal m u v (base V) (base W)
      (S.specialized Z Q x hx) (S'.specialized Z Q x hx)

structure ProjectedLine (R : RealParameters.{u}) where
  u : (world V)ˣ
  v : (world W)ˣ
  hu : IsPrimitiveRoot u m
  hv : IsPrimitiveRoot v m
  all_points : ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    (∀ w : Place F, Primes.below w = ℓ → Small w a 1) →
      S.localData S' Z Y a ha R u v

variable {S S' Z}

omit [NumberField K] in
theorem ProjectedLine.onLine (h : S.ProjectedLine S' Z R)
    (hm : 0 < m) (B : Parameters.{u}) :
    Nonempty (S.OnLine S' Z R (Hodge.parameters (adicParameters B))) := by
  obtain ⟨C⟩ := comparison_exists V.D
  obtain ⟨D⟩ := comparison_exists W.D
  obtain ⟨j,hj⟩ := matching_roots C.j D.j
    (IsPrimitiveRoot.coe_units_iff.mpr h.hu) (IsPrimitiveRoot.coe_units_iff.mpr h.hv) hm
  refine ⟨C,j,.localField V S.κ C j,?_⟩
  intro F _ _ _ Y hr a ha hs
  obtain ⟨ho,hb,hc⟩ := h.all_points Y hr a ha hs
  exact ⟨ho,hb,(hc.compare h.hu h.hv (j:=j.toRingHom) (i:=RingHom.id _) hj).counts⟩

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RealLefschetzAtPrime
section



/-! # A single coefficient prime on the totally real base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction Primes Dwork.Fermat
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace Mirror
variable {K F E : Type u} [Field K] [NumberField K] [Field F] [Field E]
    {m n q : ℕ} [NeZero m] {ζ : F} {u : Eˣ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000

open GoodPencil
variable {t : K} {ω : AlgebraicClosure K}

local instance bottomPrime1 (z : Frobenius K) : z.v.val.IsMaximal := res_max z.v
local instance residueField1 (v : Place K) [v.val.IsMaximal] : Field (residueAt v) :=
  Ideal.Quotient.field v.val

open SinglePlace SinglePlace.Middle RelativeFrobenius Coefficient OrderedFlag
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    [CharZero V.D] [CharZero W.D] {a : (Closure V.D)ˣ} {b : (Closure W.D)ˣ}
    {r : GK K →* GL ι V.D} {s : GK K →* GL ι W.D}
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 485000

def GoodFormula (t : K) (hω : IsPrimitiveRoot ω m) (a : (Closure V.D)ˣ)
    (r : GK K →* GL ι V.D) : Prop :=
  AtGood fun z : Frobenius K ↦ Primes.Unramified r z.v ∧
    ∀ h : ReductionAt z.v t m, ∀ d : ℕ, 0 < d →
      Nonempty (Realization (down z h.value) (primitive z h hω) a (Primes.norm z.v ^ d)
        (((base V).comp (inc V)).mapMatrix (r (z.φ⁻¹ ^ d)).val))

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem common (ht : t^m ≠ 1) (hm : Fintype.card ι + 2 < m) (hω : IsPrimitiveRoot ω m)
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b m)
    (hr : GoodFormula t hω a r) (hs : GoodFormula t hω b s) :
    FixedReal m a b (base V) (base W) r s := by
  obtain ⟨T,hT,hg⟩ := (AtGood.pair hr hs).pair (outside_finite t ht)
  refine ⟨T,hT,fun z hz ↦ ?_⟩
  obtain ⟨⟨⟨u₁,hf₁⟩,⟨u₂,hf₂⟩⟩,⟨h⟩⟩ := hg z hz
  refine ⟨u₁,u₂,fun d hd ↦ ?_⟩
  obtain ⟨A⟩ := hf₁ h d hd
  obtain ⟨B⟩ := hf₂ h d hd
  exact .geometric (power (Fintype.card ι) (primitive z h hω)) (count (down z h.value) _)
    (A.action hm ha) (B.action hm hb)

end Mirror
end BUFM.PositiveBG

end
end


-- Positive.RealSheafComparison
section


/-! # Separate good-fibre and local inputs for real specializations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
open Coefficient
variable [CharZero V.D] [CharZero W.D] [NeZero m]
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {v : (world W)ˣ}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 450000

def Lefschetz (hω : IsPrimitiveRoot ω m) (u : (world V)ˣ) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    Mirror.GoodFormula a (hω.map_of_injective Y.e.injective) u (S.specialized Z Y a ha)

/-- The two local conclusions of BLGHT, Lemmas 5.1 and 5.3. -/
def Local (R : RealParameters.{u}) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [Algebra K F] (Y : FieldView K F),
    RealBase F → ∀ (a : F) (ha : a^m ≠ 1),
    OddBoundary m p a (S.avatar Z Y a ha) ∧
    ((∀ w : Place F, Primes.below w = p → Small w a 1) →
      R.ordinary S.embed (RingHom.id (world V)) (S.avatar Z Y a ha))

variable {S S' Z}

def project (hm : Fintype.card ι + 2 < m) (hω : IsPrimitiveRoot ω m)
    (hu : IsPrimitiveRoot u m) (hv : IsPrimitiveRoot v m)
    (h₁ : S.Lefschetz Z hω u) (h₂ : S'.Lefschetz Z hω v)
    (hl : S'.Local Z R) : S.ProjectedLine S' Z R where
  u := u
  v := v
  hu := hu
  hv := hv
  all_points := by
    intro F _ _ _ Y hr a ha hs
    obtain ⟨hb,ho⟩ := hl Y hr a ha
    exact ⟨ho hs,hb,Mirror.common ha hm (hω.map_of_injective Y.e.injective)
      hu hv (h₁ Y hr a ha) (h₂ Y hr a ha)⟩

end Sheaf

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.UntwistedRealPencil
section



/-! # Untwisted middle cohomology and the Tate exponent of the real pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Dwork.Correction Coefficient

/-- The cup product on the unshifted summand takes values in the
Tate line of degree two minus the degree of the pencil. -/
structure Untwisted (π : Γ →* GK K) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (V : Curves.Valuation.{u} p) (m : ℕ) where
  κ : ℤ_[p] →+* V.D
  r : Γ →* GL ι V.D
  J : GL ι V.D
  skew : J.valᵀ = -J.val
  form : ∀ g, (r g).valᵀ * J.val * (r g).val =
    (cyclicPower K κ ((m:ℤ)-2) (π g)).val • J.val
  continuous : ∀ n : ℕ, IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (r g).val

namespace Untwisted
variable (S : Untwisted π ι V m)

def degree (m n : ℕ) := (m-1-n)/2

def shift : Γ →* V.Dˣ :=
  (cyclicPower K S.κ (-(degree m (Fintype.card ι) : ℤ))).comp π

omit [NumberField K] in
theorem shift_value (g : Γ) :
    S.shift g = (Units.map S.κ.toMonoidHom (epsilon K p (π g))) ^ degree m (Fintype.card ι) := by
  change AtCoefficient.weight S.κ (π g) ^ (-(degree m (Fintype.card ι) : ℤ)) = _
  rw [AtCoefficient.weight,map_inv,zpow_neg,inv_zpow,inv_inv,zpow_natCast]

omit [NumberField K] in
theorem shift_factors (hm : Odd m) (hn : Even (Fintype.card ι)) (hd : Fintype.card ι + 1 < m)
    (g : Γ) :
    S.shift g * S.shift g * cyclicPower K S.κ ((m:ℤ)-2) (π g) =
      cyclicPower K S.κ ((Fintype.card ι:ℤ)-1) (π g) := by
  let w := AtCoefficient.weight S.κ (π g)
  change w ^ (-(degree m (Fintype.card ι) : ℤ)) * w ^ (-(degree m (Fintype.card ι) : ℤ)) *
    w ^ ((m:ℤ)-2) = w ^ ((Fintype.card ι:ℤ)-1)
  rw [← zpow_add,← zpow_add]
  congr 1
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  unfold degree
  omega

abbrev twisted := Dwork.Correction.twist S.r S.shift

omit [NumberField K] in
theorem form_after (hm : Odd m) (hn : Even (Fintype.card ι)) (hd : Fintype.card ι + 1 < m)
    (g : Γ) :
    (S.twisted g).valᵀ * S.J.val * (S.twisted g).val =
      (cyclicPower K S.κ ((Fintype.card ι:ℤ)-1) (π g)).val • S.J.val := by
  change ((S.shift g).val • (S.r g).val)ᵀ * S.J.val * ((S.shift g).val • (S.r g).val) = _
  rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,S.form,
    ← S.shift_factors hm hn hd,Units.val_mul,Units.val_mul,smul_smul,smul_smul,mul_assoc]

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.GeometricTwistIsTrivial
section


/-! # The normalized lattice and its unchanged action on the geometric group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Dwork.Correction Coefficient

namespace Untwisted
variable (S : Untwisted π ι V m) (hc : Continuous π)
    (hm : Odd m) (hn : Even (Fintype.card ι)) (hd : Fintype.card ι + 1 < m)

include hc in
omit [NumberField K] in
theorem levels (n : ℕ) : IsLocallyConstant fun g ↦
    (Polar.πn (maximalIdeal V.D) n).mapMatrix (S.twisted g).val := by
  have h : IntegralChar S.shift := (cyclic_lc S.κ _).pull hc
  let f := Polar.πn (maximalIdeal V.D) n
  have he : (fun g ↦ f.mapMatrix (S.twisted g).val) =
      fun g ↦ (coeffMod V.D n (S.shift g)).val • f.mapMatrix (S.r g).val := by
    funext g
    exact Matrix.map_smul' f _ _ (map_mul f)
  rw [he]
  exact ((h n).prodMk (S.continuous n)).comp (fun z ↦ z.1.val • z.2)

def lattice (hc : Continuous π) (hm : Odd m) (hn : Even (Fintype.card ι))
    (hd : Fintype.card ι + 1 < m) : Sheaf π ι V where
  κ := S.κ
  t := S.twisted
  J := S.J
  skew := S.skew
  form := S.form_after hm hn hd
  continuous := S.levels hc

abbrev reduction := (GeneralLinearGroup.map (residue V.D)).comp S.r
abbrev pairing := GeneralLinearGroup.map (residue V.D) S.J

omit [NumberField K] in
theorem geometric {g : Γ} (hg : g ∈ π.ker) :
    (S.lattice hc hm hn hd).bar g = S.reduction g := by
  have he : S.shift g = 1 := by rw [shift,MonoidHom.comp_apply,show π g = 1 from hg,map_one]
  have ht : S.twisted g = S.r g := Units.ext (by
    change (S.shift g).val • (S.r g).val = _
    rw [he,Units.val_one,one_smul])
  exact congrArg (GeneralLinearGroup.map (residue V.D)) ht

end Untwisted

end RealCohomology
end BUFM.PositiveBG

end
end
