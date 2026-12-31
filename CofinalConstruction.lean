import RationalField



/-! The patched construction after an arbitrary further CM field enlargement. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Simultaneous disjointness and the local conditions for the fixed source -/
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

open SectionTen Flags Requirements OrderedFlag AtCoefficient Completions
open SinglePlace Dwork.Correction
open DescentPrime Primes.Marking.Ambient.Projection AfterPotential
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 15000

variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
  {U₀ : OpenNormalSubgroup (GK L)} {H₀ : OpenNormalSubgroup (GK N)}
  [Fintype T] {b j : ℕ}

include e in
omit [NumberField M] in
theorem build_uniform
    (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (L₀ : LocalLaws.{u})
    (hy : Y.Standard) (Φ : WeilSpectrum A₀)
    (D₀ : DefiniteCatalogue.{u})
    (hL : BUFM.Torsion.BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.levels D₀ E)
    (hd₀ : D₀.descends) (hr : D₀.realizes Φ)
    (hn : 2 ≤ n) (hf : SinglePrime.FullInertia F p)
    (ho : ∀ v : atPrime N p, ∀ w, Above w v.val → OrdinaryOn b₁.ring s.r w H₀)
    (hu : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup)
    (hd : OpenOutcome a.B U₀ a.d p a.threshold
        (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R)
    (hc : CharacterBounds N p b)
    (hb : Depth N p b (Rows (D.JAny × Fin n) O))
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          ∃ T', Φ.occurs V' b₁.ring ((twist s.r r.ξ⁻¹).comp Z.emb) T' ∧
            ∀ v ∈ atField A a.d, WeilSpectrum.TrivialAt (ι:=Rows (D.JAny × Fin n) O) T' V' v) :
    BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed E Y := by
  apply BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed.over e.base e.prior Z
  intro H
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨w,⟨f⟩⟩ := BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.framed e E H L₀ hf
    (Coefficient.injective b₁.ring) ho hu hd b₁.roots
  obtain ⟨u,ha⟩ := BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.admissible E w
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨T',hπ,ht'⟩ := ht
  obtain ⟨χ,hn',he⟩ := e.compatible hy r
  let a₁ := BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.atSystem E w f hc
  letI : DecidableEq a₁.X.WeightIndex := Classical.decEq _
  have hh := globalReady E w L₀ f hc hd.toSpecification hd.old_depth (e.uniform hb) he
  obtain ⟨B,hB,hN⟩ := BUFM.Spread.BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.matrices D₀ E hL hd₀ hr
    (u:=u) (Y.positive_field e.base) ha (Selected.covers (a:=a)) H hn' w.params hh
    hπ (e.outside hn' he) ht' (BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.beforeTwist E w f hc he)
  have hJ := BUFM.Spread.BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.WithMatrices.jacquet a₁ (E:=E)
    (θ:=BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.central_weights E w r f hc)
    (D₁:=BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.all_scalars E w r f hc L₀ hd.toSpecification)
    ⟨B,inferInstance,hB,hN⟩
  have hW := BUFM.Spread.BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.WithJacquet.weights a₁
    (BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.compared E w f hc L₀ hd.toSpecification) hJ
  have hM := BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.markings E w r (w.calibrated r hn hf f) hc hW
  exact ⟨(BUFM.Weighted.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.atFrames E w f).choice hc,
    BUFM.Spread.BUFM.FrameFull.BUFM.PositiveBG.FieldLevel.from_levels a₁ hM (BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.unit w.params E)⟩


end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance Sites PadicInt CutAt
variable [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
  {t D : ℕ} {B : AlgebraicField L} {R : FieldView L A}
  {U : OpenNormalSubgroup (GK L)}

theorem ascending (a : Specification R U d p t D b h) (hd : d.Finite)
    (V : FieldView A K) : ∃ D', Specification (R.tower V) U d p t D' b h := by
  obtain ⟨D',hD⟩ := ((RationalSet.finite K hd).image Sites.degree).bddAbove
  refine ⟨D',?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv l hl g hg
    rw [← R.tower_emb]
    exact a.small _ ((down A v).mpr hv) _ (V.above_below hl) _ (V.decomp_down hg)
  · intro v hv
    refine (a.large _ ((down A v).mpr hv)).trans (Nat.le_of_dvd (degree_positive v) ?_)
    exact ⟨relative _ _,absolute_degree (L:=A) rfl⟩
  · intro v hv _
    exact hD ⟨v,hv,rfl⟩
  · intro v hv l hl g hg
    change toZModPow 2 (epsilon K p g).val = 1
    rw [← V.cyclotomic]
    exact a.roots _ ((down A v).mpr hv) _ (V.above_below hl) _ (V.decomp_down hg)
  intro v hv he l hl g hg
  change toZModPow (b+h) (epsilon K p g).val = 1
  rw [← V.cyclotomic]
  exact a.old _ ((down A v).mpr hv) (by rw [RationalSet.same]; exact he) _
    (V.above_below hl) _ (V.decomp_down hg)


theorem open_over (a : Outcome B U d p t m D b h R)
    (hd : d.Finite) (V : FieldView A K)
    (hr : RealBase K) (hb : (R.tower V).subfield.fieldRange ⊓ B = ⊥) :
    ∃ D', OpenOutcome B U d p t m D' b h (R.tower V) := by
  obtain ⟨D',hD⟩ := ascending a.toSpecification hd V
  exact ⟨D',hD,hr,hb,(EqualMass.of_copies a.copies).along K,a.old_depth⟩

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance Sites PadicInt CutAt
open SinglePlace CyclicTower Dwork.Correction
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀}
/-- A realization on a further CM extension. The real field may have arbitrary
    local degrees. The open subgroup records the required finite inertia kernels. -/
inductive Beyond [LinearOrder ι] (Φ : WeilSpectrum S₀) (Q : FieldView L N)
    (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D)
    (B : AlgebraicField L) (H : OpenNormalSubgroup (GK N))
    [Algebra L A] (Y : FieldView L A) : Prop
  | over {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra A F] [Algebra L F] [IsScalarTower L A F]
      [Algebra F K] [Algebra N K] (W : FieldView A F)
      (T : FieldView F K) (Z : FieldView N K)
      (real : RealBase F) (degree : finrank F K = 2)
      (avoid : (Y.tower W).subfield.fieldRange ⊓ B = ⊥)
      (square : ∀ g, Q.emb (Z.emb g) = (Y.tower W).emb (T.emb g))
      (I : WeilInertia K (Fintype.card ι)) (occurs : Φ.occurs T κ (r.comp Z.emb) I)
      (kernel : ∀ g, Z.emb g ∈ H.toSubgroup → I.clean g)

/-- Cofinality over all real extensions disjoint from a fixed finite one. -/
def Cofinal [LinearOrder ι] (Φ : WeilSpectrum S₀) (Q : FieldView L N)
    (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D) : Prop :=
  ∀ (B : AlgebraicField L), FiniteDimensional L B → IsGalois L B →
  ∀ H₀ : OpenNormalSubgroup (GK N),
    ∃ (D : AlgebraicField L) (_ : FiniteDimensional L D) (_ : IsGalois L D)
      (H : OpenNormalSubgroup (GK N)), H.toSubgroup ≤ H₀.toSubgroup ∧
      ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A] (Y : FieldView L A),
        RealBase A → Y.subfield.fieldRange ⊓ D = ⊥ → Beyond Φ Q κ r B H Y

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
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
variable (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

open DescentPrime Primes.Marking.Ambient.Projection
set_option maxHeartbeats 10200000
set_option synthInstance.maxHeartbeats 800000


open AfterPotential
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
theorem Centered.construct_uniform {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (L₀ : LocalLaws.{u}) (hy : Y.Standard) (Φ : WeilSpectrum A₀)
    (D₀ : DefiniteCatalogue.{u})
    (hL : BUFM.Torsion.BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.levels D₀ E)
    (hd₀ : D₀.descends) (hr : D₀.realizes Φ)
    (T₀ : SolubleLaws.{u}) (hn : 2 ≤ n)
    (hc : RealLift φ c) (hf : SinglePrime.FullInertia F p)
    (co : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          AfterPotential.Cofinal Φ Q b₁.ring (twist s.r r.ξ⁻¹)) :
    BUFM.Spread.BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.Constructed E Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨C,b₀,hb⟩ := BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.precision s E hn
  obtain ⟨b₂,ht⟩ := duration N (Rows (D.JAny × Fin n) O) p (E.fields.split N)
  obtain ⟨a⟩ := b₁.first.prescribe C b₁.finite
  obtain ⟨H₁,h₁⟩ := b₁.potential.uniform (E.fields.conjugate N)
  obtain ⟨B,hB,hG,H,hH,hfurther⟩ := co a.B a.finite a.normal H₁
  obtain ⟨U₀,hU,hu⟩ := shrink Q a.D₀ H
  have hm : 0 < Requirements.copies (D.JAny × Fin n) O := pow_pos (by decide) _
  obtain ⟨A,_,_,_,Y₀,j,b,hb',_,d⟩ := BUFM.FrameFull.BUFM.PositiveBG.Completions.SolubleLaws.real_field
    T₀ E b₁.real B hB hG U₀ a.finitely (mem_active.mp a.contains).1 a.threshold
    (Fintype.card (Rows (D.JAny × Fin n) O)) (max b₀ b₂) b₁.l hm
  cases hfurther A Y₀ d.totally d.avoid with
  | @over A' K _ _ _ _ _ _ _ _ _ W V' Z hreal hq hav comm T hπ hker =>
    letI : Algebra F A' := Algebra.compHom A' (algebraMap F L)
    letI : IsScalarTower F L A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    letI : Algebra F K := Algebra.compHom K (algebraMap F A')
    letI : IsScalarTower F A' K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    letI : Algebra M K := Algebra.compHom K (algebraMap M N)
    letI : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨j',hs⟩ := ascending d.toSpecification a.finitely W
    have hs' : LocallySplit (Y₀.tower W) a.D₀ a.d :=
      fun y hy w hw g hg ↦ hU (hs.small y hy w hw g hg)
    obtain ⟨X,e⟩ := a.select hc hreal hav hs' hq comm
    letI := (RationalSet.finite A' a.finitely).fintype
    have ho : OpenOutcome a.B U₀ a.d p a.threshold
        (Requirements.copies (D.JAny × Fin n) O) j' b b₁.l (Y₀.tower W) :=
      ⟨hs,hreal,hav,(EqualMass.of_copies d.copies).along A',d.old_depth⟩
    refine Selected.build_uniform (r:=r) e E L₀ hy Φ D₀ hL hd₀ hr hn hf
      (fun v w hw ↦ (h₁ v w hw).mono hH) hu ho (hb b (max_le_iff.mp hb').1)
      (ht b (max_le_iff.mp hb').2) ⟨T,hπ,?_⟩
    intro v hv l hl x hx
    apply hker x
    apply hu
    rw [comm]
    exact hs.small v hv l hl _ (inertia_le l hx)

end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny
end


