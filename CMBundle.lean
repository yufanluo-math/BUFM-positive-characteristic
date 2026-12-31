import Thm13Spectra



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
variable [Algebra H K] {Q : FieldView H K}
variable {E Ω : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {A : Spectra.{u}} {R : RealParameters.{u}} {Λ : CoefficientTheory.{u}} {U : Parameters.{u}}
    {b : FractionRing V.D →+* E} {i : E →+* Ω}



theorem dual_equation (h : IntegralSimilitude κ r J) :
    Equation id r J⁻¹ (cyclicPower H κ ((Fintype.card ι:ℤ)-1)) :=
  fun g ↦ inverse_similitude (A:=r g) (B:=J) (h g)

theorem real_to_cm (Q : FieldView H K) (hd : finrank H K = 2)
    (he : Even (Fintype.card ι)) (h : IntegralSimilitude κ r J) (hJ : J.valᵀ = -J.val) :
    TatePairing Q κ (r.comp Q.emb) ((Fintype.card ι:ℤ)-1) := by
  intro φ x hx
  obtain ⟨σ,hσ⟩ := Q.induced_action hd x
  let τ := fun g : GK H ↦ x * g * x
  have hτ (g) : τ g * x = x * id g := by
    rw [show τ g = x*g*x from rfl,mul_assoc _ x x,hx.square,mul_one]
    rfl
  have ht (g : GK K) : Q.emb (σ g) = τ (Q.emb g) := by
    rw [show τ (Q.emb g) = x*Q.emb g*x from rfl,←hσ,mul_assoc,hx.square,mul_one]
  have h₀ := dual_equation h
  refine ⟨σ,r x * J⁻¹,hσ,h₀.symmetric hx.square rfl (cyclic_power_sign κ he hx)
    (inverse_alternating (B:=J) hJ),?_⟩
  have hs := (h₀.switch hτ).restrict Q.emb (σ₀:=σ) ht
  have hpow (t : ℤ) : (cyclicPower H κ t).comp Q.emb = cyclicPower K κ t :=
    MonoidHom.ext (power_pull Q κ t)
  rw [hpow] at hs
  exact hs

theorem integral_pull (Q : FieldView H K) (h : IntegralSimilitude κ r J) :
    IntegralSimilitude κ (r.comp Q.emb) J := by
  intro g
  simpa only [power_pull,MonoidHom.comp_apply] using h (Q.emb g)



theorem nonreal_up [Algebra K N] (h : Nonreal K) : Nonreal N := by
  intro f
  obtain ⟨x,hx⟩ := h (f.comp (algebraMap K N))
  exact ⟨algebraMap K N x,hx⟩

theorem unique_tower [Algebra F H] [Algebra F K] (hF : finrank ℚ F = 1) :
    IsScalarTower F H K := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  obtain ⟨a,rfl⟩ := Primes.Rational.all_rat hF z
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap F K).comp (algebraMap ℚ F))
    (((algebraMap H K).comp (algebraMap F H)).comp (algebraMap ℚ F))) a

theorem square_avoidance [Algebra F H] [Algebra F K] [Algebra F L] [Algebra F N]
    [Algebra H L] [Algebra L N] [Algebra K N]
    [IsScalarTower F H K] [IsScalarTower F H L] [IsScalarTower F K N] [IsScalarTower F L N]
    (U : FieldView F H) (Q : FieldView H K) (Z : FieldView K N)
    (W : FieldView H L) (T : FieldView L N)
    (hq : ∀ y, Q.emb (Z.emb y) = W.emb (T.emb y)) :
    ((U.tower W).tower T).subfield.fieldRange = ((U.tower Q).tower Z).subfield.fieldRange := by
  have he : ((U.tower W).tower T).emb = ((U.tower Q).tower Z).emb := by
    ext g : 1
    rw [←FieldView.tower_emb,←FieldView.tower_emb,←FieldView.tower_emb,
      ←FieldView.tower_emb,hq]
  apply le_antisymm
  · apply FieldView.subfield_le
    rw [he]
  · apply FieldView.subfield_le
    rw [he]

theorem recover_periods {A : Spectra.{u}} (hA : Correspondence A) (hr : RealBase H)
    (hi : Nonreal K) (hd : finrank H K = 2) (he : Even (Fintype.card ι))
    (hn : 2 ≤ Fintype.card ι) (h : IntegralSimilitude κ r J) (hJ : J.valᵀ = -J.val)
    (φ : H →+* ℂ) (x : GK H) (hx : RealLift φ x)
    (ha : A.polarized.models.realizes Q κ (r.comp Q.emb))
    (hs : SteinbergLattice κ (r.comp Q.emb)) :
    ∃ (E : Type u) (_ : Field E) (j : FractionRing V.D →+* E),
      InitialPeriods j κ (r.comp Q.emb) := by
  obtain ⟨σ,S,hσ,_,hq⟩ := real_to_cm Q hd he h hJ φ x hx
  exact hA.ordinary hn (hA.descent Q κ _ σ x φ S hr hi hd hx hσ ha hq) hs

theorem no_root_cm {k : Type u} [Field k] {s : GK H →* GL ι k}
    (hx : ∃ x, (epsilon H p x).val = -1) (hv : SameValues p s Q)
    (hp : 2 < p) (ζ : K) : ¬ IsPrimitiveRoot ζ p := by
  intro hz
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,_,hy⟩ := hv x
  have ho := hz.map_of_injective (algebraMap K (AlgebraicClosure K)).injective
  have ha := (BaseChange.OrdinaryDual.OrdinaryPair.stabilizer_primitive ho y).mp (y.commutes ζ)
  rw [MonoidHom.mem_ker] at ha
  have ht := congrArg Units.val ha
  change PadicInt.toZModPow 1 (epsilon K p y).val = 1 at ht
  rw [hy,hx,map_neg,map_one] at ht
  have htwo : (↑(2 : ℕ) : ZMod (p^1)) = 0 := by
    rw [Nat.cast_ofNat,one_add_one_eq_two.symm,←neg_eq_iff_add_eq_zero.mp ht]
  have hd := (CharP.cast_eq_zero_iff _ (p^1) 2).mp htwo
  rw [pow_one] at hd
  exact (not_lt.mpr (Nat.le_of_dvd (by decide) hd)) hp

def UniformLocal (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (κ : ℤ_[p] →+* V.D) (b : FractionRing V.D →+* E) (i : E →+* Ω)
    (r : GK H →* GL ι V.D) : Prop :=
  ∀ {N : Type u} [Field N] [NumberField N] [Algebra H N] (Z : FieldView H N),
    Λ.regularCrystal κ b (r.comp Z.emb) ∧ LocalFlag b (r.comp Z.emb) ∧
      ∃ a, weightZero a ∧ U.graded (b.comp ((inc V).comp κ)) i (scalarExtension b (r.comp Z.emb)) a

abbrev reduction (r : GK H →* GL ι V.D) :=
  (GeneralLinearGroup.map (residue V.D)).comp r

theorem eligible (hr : RealBase H) (hi : Nonreal K) (hd : finrank H K = 2)
    {φ : H →+* ℂ} {x : GK H} (hx : RealLift φ x)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι)
    (hl : 2 * (Fintype.card ι + 1) ≤ p) (h : OrdinaryLattice R κ b i r J)
    (hh : UniformLocal Λ U κ b i r) (hcy : CyclotomicSimple p (latticeBar r))
    (hv : SameValues p (reduction r) Q) :
    EligibleSystem Λ Q κ b (r.comp Q.emb) ((Fintype.card ι:ℤ)-1) := by
  refine ⟨hr,hi,hd,by omega,hl,hn,no_root_cm ⟨x,hx.cyclo p⟩ hv (by omega),
    hv.simple hcy,(hh Q).1,?_,restrict_finite Q h.finite,fun _ _ hy ↦ cyclic_power_sign κ he hy,
    real_to_cm Q hd he h.integral h.alternating,(hh Q).2.1⟩
  exact fun n ↦ (h.levels n).comp_continuous Q.continuous

theorem reduction_lc (h : ∀ n, IsLocallyConstant (modLevel r n)) :
    IsLocallyConstant (reduction r) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h 1) x] with y hy
  apply Units.ext
  ext a b
  have h₁ := congrArg (fun z ↦ z a b) hy
  change Ideal.Quotient.mk (maximalIdeal V.D ^ 1) ((r y).val a b) =
    Ideal.Quotient.mk (maximalIdeal V.D ^ 1) ((r x).val a b) at h₁
  rw [Ideal.Quotient.eq, pow_one] at h₁
  exact sub_eq_zero.mp ((map_sub (residue V.D) _ _).symm.trans
    ((residue_eq_zero_iff _).mpr h₁))

theorem cm_field [Algebra F H] (Y : FieldView F H) {B : AlgebraicField F}
    (hB : FiniteDimensional F B) (hy : Y.subfield.fieldRange ⊓ B = ⊥)
    (h : ∀ n, IsLocallyConstant (modLevel r n)) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra H K)
      (_ : Algebra F K) (_ : IsScalarTower F H K) (Q : FieldView H K),
      Nonreal K ∧ finrank H K = 2 ∧ (Y.tower Q).subfield.fieldRange ⊓ B = ⊥ ∧
      SameValues p (reduction r) Q := by
  obtain ⟨C,hC,_,hc⟩ := next_avoidance Y hB
  obtain ⟨D,hD,_,hd⟩ := finite_avoidance p (reduction_lc h)
  obtain ⟨K,i₁,i₂,i₃,i₄,i₅,Q,hn,hk,hq⟩ := FieldView.imaginary_avoid F
    (IntermediateField.finiteDimensional_sup C D)
  have hc' : Q.subfield.fieldRange ⊓ C = ⊥ := bot_unique
    ((inf_le_inf_left _ (le_sup_left (a:=C) (b:=D))).trans hq.le)
  have hd' : Q.subfield.fieldRange ⊓ D = ⊥ := bot_unique
    ((inf_le_inf_left _ (le_sup_right (a:=C) (b:=D))).trans hq.le)
  exact ⟨K,i₁,i₂,i₃,i₄,i₅,Q,hn,hk,Y.avoids_tower Q hy hc' hc,hd K Q hd'⟩

def ZeroOver (U : Parameters.{u}) (b : FractionRing V.D →+* E) (i : E →+* Ω)
    [Algebra L N] (T : FieldView L N) (w : GK N →* GL ι V.D) : Prop :=
  ∃ (a : (N →ₐ[ℚ] Ω) → ι → ℤ) (π : ParameterData N ι Ω), weightZero a ∧
    U.cusp T π a ∧ CompatibleAt π p i (scalarExtension b w)

inductive ZeroPoint [Algebra F H] (Y : FieldView F H) (B : AlgebraicField F) (U : Parameters.{u})
    (b : FractionRing V.D →+* E) (i : E →+* Ω) (r : GK H →* GL ι V.D) : Prop
  | point {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
      [Algebra H L] [Algebra L N] [Algebra F L] [IsScalarTower F H L] [Algebra F N]
      [IsScalarTower F L N] (W : FieldView H L) (T : FieldView L N)
      (hr : RealBase L) (hn : Nonreal N) (hd : finrank L N = 2)
      (hv : ((Y.tower W).tower T).subfield.fieldRange ⊓ B = ⊥)
      (hz : ZeroOver U b i T ((r.comp W.emb).comp T.emb))

theorem zero_point [Algebra F H] (Y : FieldView F H) {B : AlgebraicField F}
    (hB : FiniteDimensional F B) (hy : Y.subfield.fieldRange ⊓ B = ⊥)
    (hF : finrank ℚ F = 1) (hr : RealBase H)
    {φ : H →+* ℂ} {x : GK H} (hx : RealLift φ x)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι)
    (hl : 2 * (Fintype.card ι + 1) ≤ p) (h : OrdinaryLattice R κ b i r J)
    (hh : UniformLocal Λ U κ b i r) (hcy : CyclotomicSimple p (latticeBar r))
    (hU : ParameterLaws U Λ A) (hP : PotentialTheorem Λ) : ZeroPoint Y B U b i r := by
  obtain ⟨K,i₁,i₂,i₃,i₄,i₅,Q,hi,hd,hv,hs⟩ := cm_field Y hB hy h.levels
  obtain ⟨C,hC,hg,hc⟩ := next_avoidance (Y.tower Q) hB
  have ho := eligible hr hi hd hx he hn hl h hh hcy hs
  cases hP ho C hC hg with
  | @extend L N _ _ _ _ _ _ _ W Z T hw ht hq hz ha =>
    letI : Algebra F L := ((algebraMap H L).comp (algebraMap F H)).toAlgebra
    letI : IsScalarTower F H L := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra F N := ((algebraMap K N).comp (algebraMap F K)).toAlgebra
    letI : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower F L N := unique_tower hF
    letI : Algebra H N := ((algebraMap K N).comp (algebraMap H K)).toAlgebra
    letI : IsScalarTower H K N := IsScalarTower.of_algebraMap_eq' rfl
    have hni := nonreal_up (N:=N) hi
    refine .point W T hw hni ht ?_ ?_
    · rw [square_avoidance Y Q Z W T hq]
      exact (Y.tower Q).avoids_tower Z hv hz hc
    obtain ⟨a,hzero,hg⟩ := (hh (Q.tower Z)).2.2
    have her : (r.comp Q.emb).comp Z.emb = r.comp (Q.tower Z).emb := by
      ext y : 1
      simp only [MonoidHom.comp_apply,Q.tower_emb]
    rw [her] at ha
    obtain ⟨π,hπ,hc⟩ := hU.recognize T hw hni ht ha hg
    have he' : (r.comp W.emb).comp T.emb = r.comp (Q.tower Z).emb := by
      ext y : 1
      simp only [MonoidHom.comp_apply,←Q.tower_emb,hq]
    rw [he']
    exact ⟨a,π,hzero,hπ,hc⟩




end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
variable [Algebra H K] {Q : FieldView H K}
variable {E Ω : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {A : Spectra.{u}} {R : RealParameters.{u}} {Λ : CoefficientTheory.{u}} {U : Parameters.{u}}
    {b : FractionRing V.D →+* E} {i : E →+* Ω}
variable [TopologicalSpace E] [T2Space E] {E' : Type u} [Field E'] [CharZero E'] [IsAlgClosed E']
    {D : Curves.Valuation.{u} ℓ} [CharZero D.D]
    {b' : FractionRing D.D →+* E'} {i' : E' →+* Ω}
    {m q : ℕ} {bad : Set ℕ}
variable {k : Type u} [Field k] {s : GK F →* GL ι k} {P : GL ι k} {C : AlgebraicField F}



theorem compare [Nonempty ι] (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (hU : ParameterLaws U Λ A)
    {w : GK K →* GL ι V.D} {s : GK K →* GL ι D.D}
    (hco : U.coefficients (b.comp ((inc V).comp κ)) i) (hb : AdicMap b)
    (hl : ∀ n, IsLocallyConstant (modLevel w n))
    (hc : FibreCounts b i i' w (scalarExtension b' s))
    (hz : ZeroOver U b' i' Q s) (hp : p ≠ ℓ)
    (hq : Further p ℓ m bad q)
    (h₁ : BlocksOver p (scalarExtension b' s)) (h₂ : BlocksOver q (scalarExtension b' s)) :
    ∃ T : GK K →* GL ι E, A.polarized.attached Q (b.comp ((inc V).comp κ)) T ∧
      GoodTraces b w T ∧ Semisimple T.range ∧ Nonempty (SingleBlock.Parameter T (epsilon K p).ker) := by
  obtain ⟨a,π,hzero,hπ,hc'⟩ := hz
  obtain ⟨T,hT,_,ha⟩ := hU.galois hco hπ hzero
  obtain ⟨z,he⟩ := BUFM.FrameFull.BUFM.PositiveBG.Specialization.at_prime M K hq.prime
  obtain ⟨g,hg,ht⟩ := h₂ z.v he z.w z.frob.1
  have haux : Auxiliary π b i w := .atPrime ℓ i' (scalarExtension b' s) z
    (he ▸ hq.away) (he ▸ hq.aux) ⟨⟨g,hg⟩,ht⟩ hc' hc
  exact ⟨T,ha (BUFM.FrameFull.BUFM.PositiveBG.Specialization.regular_at M h₁ hp hc'),BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.Auxiliary.untwisted M haux hT hb hl⟩

theorem integral_extend {D : Curves.Valuation.{u} p} (f : V.D →+* D.D)
    (h : IntegralSimilitude κ r J) :
    IntegralSimilitude (f.comp κ) ((GeneralLinearGroup.map f).comp r)
      (GeneralLinearGroup.map f J) := by
  intro g
  rw [← cyclic_over]
  have hh := congrArg f.mapMatrix (h g)
  rw [map_mul,map_mul] at hh
  convert hh using 1
  ext a b
  exact (map_mul f _ _).symm

inductive SymplecticCM (p : ℕ) [Fact p.Prime] (A : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | point {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
      [Algebra F L] [Algebra L N] [Algebra F N] [IsScalarTower F L N]
      (W : FieldView F L) (T : FieldView L N)
      (hr : RealBase L) (hn : Nonreal N) (hd : finrank L N = 2)
      (hv : (W.tower T).subfield.fieldRange ⊓ C = ⊥)
      {D : Curves.Valuation.{u} p} [CharZero D.D] (κ : ℤ_[p] →+* D.D)
      (f : k →+* ResidueField D.D) (h : ℕ) (roots : RootList p h ι D.D)
      (large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField D.D))
      (w : GK L →* GL ι D.D) (J : GL ι D.D) (u : GL ι (ResidueField D.D))
      (hw : IntegralSimilitude κ w J) (ha : J.valᵀ = -J.val)
      (hu : PolarizedIsometry f (s.comp W.emb) P w J u)
      (hm : A.polarized.models.realizes T κ (w.comp T.emb))
      (hs : SteinbergLattice κ (w.comp T.emb))

theorem enlarge [Nonempty ι] [Algebra F H] [Algebra F K] [IsScalarTower F H K]
    (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) {Y : FieldView F H}
    (hr : RealBase H) (hn : Nonreal K) (hd : finrank H K = 2)
    (hv : (Y.tower Q).subfield.fieldRange ⊓ C = ⊥)
    (hi : IntegralSimilitude κ r J) (ha : J.valᵀ = -J.val)
    {f : k →+* ResidueField V.D} {u : GL ι (ResidueField V.D)}
    (hu : PolarizedIsometry f (s.comp Y.emb) P r J u)
    {T : GK K →* GL ι E} (ht : A.polarized.attached Q (b.comp ((inc V).comp κ)) T)
    (hT : GoodTraces b (r.comp Q.emb) T) (hs : Semisimple T.range)
    (Z : SingleBlock.Parameter T (epsilon K p).ker) : SymplecticCM p A s P C := by
  obtain ⟨D,g,j,hg,hl,he,⟨h,⟨roots⟩⟩,large⟩ :=
    tame_enlargement ((BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.fields M).extensions p Fact.out) b ι
  haveI : CharZero D.D := charZero_of_injective_ringHom hg
  have he' : j.comp ((inc D).comp (g.comp κ)) = b.comp ((inc V).comp κ) :=
    RingHom.ext fun x ↦ he (κ x)
  have ho := hT.extend he
  refine .point Y Q hr hn hd hv (g.comp κ) ((ResidueField.map g).comp f) h roots large
    _ _ _ (integral_extend g hi) (skew_extend ha g) (hu.extend g) ?_ (BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.GoodTraces.before ho M hs Z)
  exact BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.GoodTraces.attach (A₀:=A) (κ:=g.comp κ) (by rw [he'];exact ht) ho M hs Z

theorem from_zero [Nonempty ι] [Algebra F H] (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (hU : ParameterLaws U Λ A)
    {Y : FieldView F H} {w : GK H →* GL ι D.D} (hp : p ≠ ℓ) (hq : Further p ℓ m bad q)
    (h₁ : BlocksOver p (scalarExtension b' w)) (h₂ : BlocksOver q (scalarExtension b' w))
    (hco : U.coefficients (b.comp ((inc V).comp κ)) i) (hb : AdicMap b)
    (hl : ∀ n, IsLocallyConstant (modLevel r n))
    (hc : RelativeFrobenius.Counts b i b' i' r w)
    (hi : IntegralSimilitude κ r J) (ha : J.valᵀ = -J.val)
    {f : k →+* ResidueField V.D} {u : GL ι (ResidueField V.D)}
    (hu : PolarizedIsometry f (s.comp Y.emb) P r J u)
    (hz : ZeroPoint Y C U b' i' w) : SymplecticCM p A s P C := by
  cases hz with
  | @point L N _ _ _ _ _ _ _ _ _ _ W T hr hn hd hv ho =>
    letI : Algebra H N := ((algebraMap L N).comp (algebraMap H L)).toAlgebra
    letI : IsScalarTower H L N := IsScalarTower.of_algebraMap_eq' rfl
    have hcomp {G : Type u} [Monoid G] (ρ : GK H →* G) :
        ρ.comp (W.tower T).emb = (ρ.comp W.emb).comp T.emb := by
      ext g : 1
      simp only [MonoidHom.comp_apply,W.tower_emb]
    have hf := hc.extend (W.tower T)
    rw [hcomp r,hcomp w] at hf
    obtain ⟨X,hX,hM,hS,⟨Z⟩⟩ := compare (w:=(r.comp W.emb).comp T.emb)
      (s:=(w.comp W.emb).comp T.emb) (b':=b') (Q:=T) M hU hco hb
      (fun n ↦ ((hl n).comp_continuous W.continuous).comp_continuous T.continuous)
      hf ho hp hq ((h₁.restrict W).restrict T) ((h₂.restrict W).restrict T)
    refine enlarge M hr hn hd hv (integral_pull W hi) ha (f:=f) (u:=u) ?_ hX hM hS Z
    refine ⟨fun g ↦ ?_,hu.isometric⟩
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,←Y.tower_emb]
    exact hu.equivariant (W.emb g)

open Dwork.Binary DiagonalOrbit
theorem transfer [Algebra F H] {Y : FieldView F H} {x : H}
    {r₀ : GK H → GL ι (ResidueField V.D)} {r₁ : GK H → GL ι (ResidueField D.D)}
    {J₀ : GL ι (ResidueField V.D)}
    (X : RealPencil R U V D r₀ J₀ r₁ m x) (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (hU : ParameterLaws U Λ A)
    (hP : PotentialTheorem Λ) (hC : FiniteDimensional F C) (hy : Y.subfield.fieldRange ⊓ C = ⊥)
    (hF : finrank ℚ F = 1) (hr : RealBase H)
    {φ : F →+* ℂ} {c : GK F} (hx : RealLift φ c)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι)
    (hl : 2 * (Fintype.card ι + 1) ≤ ℓ)
    (hp : 2 < p) (hm : ¬ p ∣ m) (hne : p ≠ ℓ)
    (hq : Further p ℓ m bad q) (ht : Specialization.Signs p ℓ q x)
    (hcy : CyclotomicSimple ℓ (latticeBar X.w'))
    (hh : UniformLocal Λ U X.κ' X.b' X.j' X.w')
    (hc : RelativeFrobenius.Counts X.b X.j X.b' X.j' X.w X.w')
    {f : k →+* ResidueField V.D} {u : GL ι (ResidueField V.D)}
    (hu : PolarizedIsometry f (s.comp Y.emb) P X.w X.B u) : SymplecticCM p A s P C := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  obtain ⟨d,τ,hd,_⟩ := Y.choose_lift hx hr
  have hz := zero_point Y hC hy hF hr hd he hn hl X.auxiliary hh hcy hU hP
  have h₁ := BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.OddBoundary.primary X.boundary M hp hm hne ht.target
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun hz ↦ hm (hz ▸ dvd_zero _))
  have h₂ := BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.OddBoundary.primary X.boundary M hq.odd (fun hd ↦ not_le_of_gt hq.degree
    (Nat.le_of_dvd hm' hd)) hq.aux ht.further
  exact from_zero M hU hne hq h₁ h₂ X.coefficients X.adic X.levels hc X.integral X.skew hu hz




end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Isometries Dwork.Binary DiagonalOrbit RealCohomology
variable {A : Spectra.{u}} {R : RealParameters.{u}} {Λ : CoefficientTheory.{u}} {U : Parameters.{u}}
    {D : Curves.Valuation.{u} ℓ} [CharZero D.D]
    {m : ℕ} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {k : Type u} [Field k] {s : GK F →* GL ι k} {P : GL ι k} {C : AlgebraicField F}
    {φ : F →+* ℂ} {c : GK F} 
set_option synthInstance.maxHeartbeats 560000
set_option maxHeartbeats 6400000



open Induction
theorem galois_source [Finite k] [CharP k ℓ] (Y : CMIndices K ι)
    {ψ : Y.σ.ker →* ℤ_[ℓ]ˣ} (a : Algebraic Y.σ Y.c Y.o ψ) (h : FullPlace K ℓ)
    (hl : 2*(Fintype.card ι+1) ≤ ℓ) (he : Even (Fintype.card ι)) :
    ∃ (r : GK K →* GL ι k) (B : GL ι k), Alternating r B
      (oddMultiplier ℓ (Fintype.card ι) K k) ∧ IsLocallyConstant r ∧ CyclotomicSimple ℓ r := by
  haveI := top_group (K := K)
  obtain ⟨s⟩ := Y.orbit.exists_section
  obtain ⟨φ,hc⟩ := Y.infinity
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨Y.o⟩
  have hc' := (oddMultiplier.signed (p := ℓ) (K := K) (k := k) (by omega) he).2 φ Y.c hc
  have h₁ := a.separation (k := k) s hl h
  have h₂ := s.moves (reduceChar k ψ) (Y.transitive a h)
  exact ⟨s.induce (reduceChar k ψ),s.pairing _,s.alternating hc' a.paired,
    s.locally Y.openKer a.reduced,DiagonalOrbit.cyclotomic h₁ h₂⟩

def Locus (Λ : CoefficientTheory.{u}) (R : RealParameters.{u}) (U : Parameters.{u})
    (V : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ) [CharZero V.D] [CharZero D.D]
    (Z : LinePaths π m) (H : RealSystems π ι V D) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Q : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (∀ v : Place L, Primes.below v = ℓ → Small v x 1) →
    ∃ X : RealPencil R U V D (H.t ∘ Z.path Q x hx) H.J (H.t' ∘ Z.path Q x hx) m x,
      UniformLocal Λ U X.κ' X.b' X.j' X.w' ∧
      RelativeFrobenius.Counts X.b X.j X.b' X.j' X.w X.w'

def StrongLocal (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (S : Sheaf π ι D) (Z : LinePaths π m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Q : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (∀ v : Place L, Primes.below v = ℓ → Small v x 1) →
      UniformLocal Λ U S.κ (Coefficient.base D) (RingHom.id (Sheaf.world D))
        (S.specialized Z Q x hx)

theorem locus {S : Sheaf π ι V} {S' : Sheaf π ι D}
    (h : S.OnLine S' Z R U) (hfull : Full π S.bar S.matrix S'.bar S'.matrix)
    (hs : StrongLocal Λ U S' Z) : Locus Λ R U V D Z (S.systems S' hfull) := by
  intro L _ _ _ Y hr a ha ht
  have hc := h.all_points Y hr a ha ht
  exact ⟨Sheaf.pencil hc h.C h.coefficients,hs Y hr a ha ht,hc.2.2⟩

theorem one_section [Algebra F K] [CharP k p]
    (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (a : Approximation.{u}) (hU : ParameterLaws U Λ A)
    (hP : PotentialTheorem Λ) (hC : FiniteDimensional F C)
    (hF : finrank ℚ F = 1) (hc : RealLift φ c)
    (hp : p ≠ 2) (hn : 0 < Fintype.card ι) (he : Even (Fintype.card ι)) (hs : SymplecticInput p s P)
    {W : FieldView F K} (hK : RealBase K) (hW : W.subfield.fieldRange ⊓ C = ⊥)
    (hl : 2*(Fintype.card ι+1) ≤ ℓ) (hne : p ≠ ℓ) (hm : ¬ p ∣ m)
    (f : k →+* ResidueField V.D) (hπ : Continuous π) (hZ : Z.Classifies)
    (H₀ : RealSystems π ι V D) (fibres : Locus Λ R U V D Z H₀)
    {r : GK K →* GL ι (ResidueField D.D)} {B : GL ι (ResidueField D.D)}
    (hB : Alternating r B (oddMultiplier ℓ (Fintype.card ι) K (ResidueField D.D)))
    (hr : IsLocallyConstant r) (hi : CyclotomicSimple ℓ r) : SymplecticCM p A s P C := by
  let H : TwoSystems π ι V D :=
    ⟨H₀.t,H₀.J,H₀.t',H₀.J',r,B,H₀.first,H₀.second,hB,H₀.continuous,H₀.continuous',hr,H₀.full⟩
  have hp' : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have hl' : ℓ ≠ 2 := by omega
  have h₀ := oddMultiplier.signed (K := K) (k := ResidueField V.D) hp he
  have h₂ := oddMultiplier.signed (K := K) (k := ResidueField D.D) hl' he
  have hres := hs.restrict W f
  obtain ⟨T⟩ := H.model hres hK hZ hπ h₀ h₂ (extend_lc f (hs.locally.comp_continuous W.continuous))
  obtain ⟨D₀,hD,_,hV⟩ := finite_avoidance ℓ H.locally
  have hX : RealPoints K T.X.A := by
    apply real_isomorphisms (W := W) (X := T.X) hK hs
    intro τ d hd
    obtain ⟨u,v,w⟩ := H.signs (P := Z) h₀ h₂ hd
    exact at_real T f rfl rfl u v w
  obtain ⟨q,hq⟩ := further p ℓ T.X.degree (Set.finite_empty)
  obtain ⟨L,_,_,_,_,_,_,Y,x,hL,ha,hd,ht⟩ :=
    specialize_above (X := T.X) a W hK hX Fact.out Fact.out hne hq hC hW hD
  obtain ⟨hx,u,v,hab⟩ := at_point T Y x
  obtain ⟨X,hlocal,hcnt⟩ := fibres Y hL _ hx ht.auxiliary
  have hsame : SameValues ℓ r Y := hV L Y ha
  have hcy : CyclotomicSimple ℓ (latticeBar X.w') :=
    change_cyclotomic v.val (fun g ↦ by rw [X.second];exact (hab g).2) (hsame.simple hi)
  rw [T.degree] at hq
  exact transfer X M hU hP hC hd hF hL hc he hn hl hp' hm hne hq ht hcy hlocal hcnt
    (X.isometry u (fun g ↦ (hab g).1))

inductive Pair (p ℓ m : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop
  | systems (V : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero D.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies) (H : RealSystems π ι V D)
    {R : RealParameters.{u}} (hc : Locus Λ R U V D Z H)

def Families (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < p → 2 < ℓ → p ≠ ℓ → 2 < m → Fintype.card ι + 2 < m → ¬ p ∣ m →
    m ∣ ℓ-1 → 0 < Fintype.card ι → Even (Fintype.card ι) →
    RealBase K → RootTrace m K → Pair p ℓ m K ι Λ U

def Construction (A : Spectra.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∀ {φ : F →+* ℂ} {c : GK F}, RealLift φ c →
    ∀ (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k p],
    0 < Fintype.card ι → Even (Fintype.card ι) →
    ∀ (s : GK F →* GL ι k) (P : GL ι k), SymplecticInput p s P →
    ∀ C : AlgebraicField F, FiniteDimensional F C → SymplecticCM p A s P C

theorem construct (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (M₀ : Approximation.{u}) (hU : ParameterLaws U Λ A)
    (hP : PotentialTheorem Λ) (a : RationalInertia.{u}) (h : Induction.Specializations.{u})
    (g : Families Λ U) : Construction A := by
  intro p hp hodd F _ _ hF φ c hreal ι k _ _ _ _ _ hn he s P hs C hc
  letI := Fintype.ofFinite k
  obtain ⟨b,_,hb⟩ := FiniteField.card k p
  obtain ⟨B,hB⟩ := (FieldView.identity F).quiet_bound hc
  have hb' : 0 < 2*b.val := Nat.mul_pos (by decide) b.property
  obtain ⟨m,hm,h₀,h₁⟩ := Dwork.Primitive.multiple hp.out.one_lt hb'
    (B + Fintype.card ι + p + 4)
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
  | systems V D hA π hπ Z hZ H hc' =>
    have hk : Nat.card k = p^b.val := Nat.card_eq_fintype_card.trans hb
    obtain ⟨f⟩ := coefficient_inclusion hk hA h₁
    have hlarge : 2*(Fintype.card ι+1) ≤ ℓ := by omega
    obtain ⟨r,B,hB,hr,hi⟩ := galois_source (k:=ResidueField D.D) Y hψ hplace hlarge he
    exact one_section M M₀ hU hP hc hF hreal hodd hn he hs hK hW hlarge hℓ hpm f
      hπ hZ H hc' hB hr hi



open InductionDomain IsolatingPrime LaunchAny PairedModel Pattern Marked
theorem odd (G : Correspondence A) (D₀ : Construction A) :
    OddFibres A.polarized.models := by
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
  letI := matrixOrder (doubles V)
  obtain ⟨a,b⟩ := rational_rank (V := V) hn
  have h₂ : 2 ≤ Fintype.card (doubles V) := by obtain ⟨i,hi⟩ := b; omega
  obtain ⟨hl,hm,hJ,_⟩ := Y.rational_target hc hp
  rw [rational_multiplier] at hm
  obtain ⟨B,hB,_,hb⟩ := FieldView.protect F p Y.prior.avoid Y.prior.finite
  have hs := symplectic_input hp b hl hm hJ
  have H := D₀ p hp F hF hc (doubles V) (ResidueField U.D.D) a b (rationalBar P c)
    (rationalForm P c) hs B hB
  cases H with
  | point W T hr hi hd hv κ f h roots large w J u he ha hu hcm hz =>
    obtain ⟨hQ,heps⟩ := hb _ (W.tower T) hv
    obtain ⟨y,ψ,hy,_⟩ := W.choose_lift hc hr
    obtain ⟨E,_,e,h₀⟩ := recover_periods G hr hi hd b h₂ he ha ψ y hy hcm hz
    exact .point (e := e) (w := w) (J := J⁻¹) hr hi hd hQ heps
      ⟨f,large,κ,h,roots⟩ ⟨dual_equation he,inverse_alternating ha,u,
        hu.representation,hu.inverse_form⟩ h₀ hcm




end PotentialCM
end BUFM.PositiveBG
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}

section
namespace Rows
variable {E : Type u} [Field E] {G : Type u} {Y : GL ι E}
    {a : ι ≃ Fin (Fintype.card ι)} {b : ι → ℤ}
    {M : G → Matrix ι ι E} {σ : G → E ≃+* E} {d : G → ℤ → E}
    {y : ι → E} {j t : ι} {w : ℤ}
def Eigen (M : G → Matrix ι ι E) (σ : G → E ≃+* E) (d : G → ℤ → E)
    (w : ℤ) (y : ι → E) :=
  ∀ g, (M g) *ᵥ (σ g ∘ y) = d g w • y

theorem pivot (a : ι ≃ Fin (Fintype.card ι)) (hy : y ≠ 0) :
    ∃ t, y t ≠ 0 ∧ ∀ k, a k < a t → y k = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let S := Finset.univ.filter (fun t ↦ y t ≠ 0)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨t,ht,h⟩ := Finset.exists_min_image S a hS
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun k hk ↦ by
    by_contra h'
    exact not_le_of_gt hk (h k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))⟩

theorem pivot_eq (he : Eigen M σ d w y)
    (ht : ∀ k, a k < a t → y k = 0) (g : G)
    (hl : ∀ k, a t < a k → M g t k = 0) :
    M g t t * σ g (y t) = y t * d g w := by
  have hj := congrFun (he g) t
  rw [mulVec,dotProduct,Finset.sum_eq_single t,Pi.smul_apply,smul_eq_mul,mul_comm (d g w)] at hj
  · exact hj
  · intro k _ hk
    rcases lt_or_gt_of_ne (a.injective.ne hk) with hk'|hk'
    · simp only [Function.comp_apply,ht k hk',map_zero,mul_zero]
    · rw [hl k hk',zero_mul]
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
end Rows
end

section
namespace Rows
variable {E : Type u} [Field E] {G : Type u} {Y : GL ι E}
    {a : ι ≃ Fin (Fintype.card ι)} {b : ι → ℤ}
    {M : G → Matrix ι ι E} {σ : G → E ≃+* E} {d : G → ℤ → E}
    {y : ι → E} {j t : ι} {w : ℤ}
theorem col_eigen (h : ∀ g, M g * (σ g).toRingHom.mapMatrix Y.val =
    Y.val * diagonal (fun j ↦ d g (b j))) (j : ι) :
    Eigen M σ d (b j) (Y.valᵀ j) := by
  intro g
  ext t
  have he := congrArg (fun A : Matrix ι ι E ↦ A t j) (h g)
  dsimp only at he
  rw [Matrix.mul_diagonal,Matrix.mul_apply] at he
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  exact he

theorem free (Y : GL ι E) (j k : ι) (h : j ≠ k) (x : E) : Y.valᵀ j - x • Y.valᵀ k ≠ 0 := by
  intro he
  have eq : Y.val *ᵥ ((Pi.single j 1 : ι → E) - x • (Pi.single k 1 : ι → E)) = Y.val *ᵥ (0 : ι → E) := by
    simpa only [mulVec_sub,mulVec_smul,mulVec_single,MulOpposite.op_one,one_smul,
      mulVec_zero] using he
  have h₀ := congrFun (Matrix.mulVec_injective_of_isUnit Y.isUnit eq) j
  simp [h] at h₀

theorem cancel (x y : ι → E) (hx : Eigen M σ d w x) (hy : Eigen M σ d w y)
    (hx' : ∀ k, a k < a t → x k = 0) (hy' : ∀ k, a k < a t → y k = 0)
    (hn : y t ≠ 0) (hd : ∀ g, d g w ≠ 0)
    (hl : ∀ g k, a t < a k → M g t k = 0) :
    Eigen M σ d w (x - (x t / y t) • y) := by
  intro g
  have ha := pivot_eq hx hx' g (hl g)
  have hb := pivot_eq hy hy' g (hl g)
  have h : σ g (x t / y t) = x t / y t := by
    rw [map_div₀]
    apply (div_eq_div_iff ((map_ne_zero _).mpr hn) hn).mpr
    have hn' : M g t t * σ g (y t) ≠ 0 := hb.symm ▸ mul_ne_zero hn (hd g)
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn')
    rw [←mul_assoc,ha,mul_comm (x t) (σ g (y t)),←mul_assoc,hb]
    ring
  have eq : (σ g ∘ (x - (x t / y t) • y)) =
      σ g ∘ x - (x t / y t) • (σ g ∘ y) := by
    ext k
    simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,h]
  rw [eq,mulVec_sub,mulVec_smul,hx g,hy g,smul_sub,smul_comm (x t / y t)]
end Rows
end

section
namespace Rows
variable {E : Type u} [Field E] {G : Type u} {Y : GL ι E}
    {a : ι ≃ Fin (Fintype.card ι)} {b : ι → ℤ}
    {M : G → Matrix ι ι E} {σ : G → E ≃+* E} {d : G → ℤ → E}
    {y : ι → E} {j t : ι} {w : ℤ}
theorem distinct (h : ∀ g, M g * (σ g).toRingHom.mapMatrix Y.val =
    Y.val * diagonal (fun j ↦ d g (b j)))
    (hl : ∀ g t k, a t < a k → M g t k = 0)
    (hd : ∀ g w, d g w ≠ 0)
    (hv : ∀ t w z, z ≠ 0 → (∀ g, M g t t * σ g z = z * d g w) →
      w = ((a t).rev.val : ℤ)) : Function.Injective b := by
  intro i j hij
  by_contra hne
  have hi := col_eigen h i
  have hj := col_eigen h j
  rw [hij] at hi
  obtain ⟨t,ht,pt⟩ := Hodge.TateFixed.Inertial.first Y a i
  obtain ⟨u,hu,pu⟩ := Hodge.TateFixed.Inertial.first Y a j
  have he : Function.Injective (fun x ↦ ((a x).rev.val : ℤ)) := by
    intro i j h
    exact a.injective (Fin.rev_injective (Fin.ext (Int.ofNat_inj.mp h)))
  have h₁ := hv t _ _ ht (fun g ↦ pivot_eq hi pt g (hl g t))
  have h₂ := hv u _ _ hu (fun g ↦ pivot_eq hj pu g (hl g u))
  have eq := he (h₁.symm.trans h₂)
  subst u
  have h₃ := cancel _ _ hi hj pt pu hu (fun g ↦ hd g _) (fun g ↦ hl g t)
  obtain ⟨v,hv',pv⟩ := pivot a (free Y i j hne (Y.val t i / Y.val t j))
  have h₄ := hv v _ _ hv' (fun g ↦ pivot_eq h₃ pv g (hl g v))
  have eq := he (h₁.symm.trans h₄)
  subst v
  apply hv'
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,transpose_apply,transpose_apply,
      div_mul_cancel₀ _ hu,sub_self]
end Rows
end

section
open Hodge Hodge.TateFixed Hodge.TateFixed.Inertial
variable {E : Type u} [Field E] [IsAlgClosed E] {i : ℤ_[p] →+* E}
    {s : GK K →* GL ι E} {B : CompletionData i}
    {τ : AlgebraicClosure K →+* E} {b : ι → ℤ}
theorem ordinary_inj (ht : Inertial.Tate.{u}) (hb : B.BasisAt s τ b)
    (ho : OrdinaryExponents i s) : Function.Injective b := by
  obtain ⟨v,hv⟩ := detect ht B τ
  obtain ⟨X,a,hl,hd⟩ := ho v
  let r := (MulAut.conj X⁻¹).toMonoidHom.comp s
  have hc : ∀ g, X⁻¹ * s g * (X⁻¹)⁻¹ = r g := fun _ ↦ rfl
  obtain ⟨S,Y,hY⟩ := Transport.basis hc hb
  let G := {z : (B.C ≃+* B.C) × GK K // Continuous z.1 ∧
    (∀ x, z.1 (B.i (i x)) = B.i (i x)) ∧ (∀ x ∈ S, z.1 (B.i x) = B.i x) ∧
    (∀ x, z.1 (B.i (τ x)) = B.i (τ (actOn z.2 x))) ∧ InertiaAt v.w z.2}
  let M := fun z : G ↦ B.i.mapMatrix (r z.val.2).val
  let σ := fun z : G ↦ z.val.1
  let d := fun (z : G) (w : ℤ) ↦ B.i (i (((epsilon K p z.val.2)^(-w)).val))
  have hs (g : GK K) : (r g).val = X.inv * (s g).val * X.val := by
    rw [← hc,inv_inv]
    rfl
  apply Rows.distinct (M:=M) (σ:=σ) (d:=d) (Y:=Y) (a:=a)
  · rintro ⟨⟨α,g⟩,ha,hz,hp,hg,hi⟩
    exact (hY α ha hz hp).2 g hg
  · rintro ⟨⟨α,g⟩,_,_,_,_,hi⟩ t k h
    change B.i ((r g).val t k) = 0
    rw [hs,hl ⟨g,inertia_le v.w hi⟩ t k h,map_zero]
  · intro z w
    exact (Units.map (B.i.comp i).toMonoidHom ((epsilon K p z.val.2)^(-w))).ne_zero
  · intro t w z hze he
    symm
    apply sub_eq_zero.mp
    apply hv S _ _ hze
    intro α ha hz hp g hg hin
    apply B.ratio
    have he' := he ⟨⟨α,g⟩,ha,hz,hp,hg,hin⟩
    change B.i ((r g).val t t) * α z = _ at he'
    rw [hs g,hd ⟨g,inertia_le v.w hin⟩ hin t,
      show unitPower (a t) = -((a t).rev.val : ℤ) by simpa using unitPower_rev (a t).rev] at he'
    exact he'
end

section
open Hodge Hodge.TateFixed Hodge.TateFixed.Inertial
variable {E : Type u} [Field E] [IsAlgClosed E] {i : ℤ_[p] →+* E}
    {s : GK K →* GL ι E} {B : CompletionData i}
    {τ : AlgebraicClosure K →+* E} {b : ι → ℤ}
def Unlabelled (i : ℤ_[p] →+* E) (s : GK K →* GL ι E) : Prop :=
  ∀ τ : AlgebraicClosure K →+* E, ∃ (B : CompletionData i) (b : ι → ℤ), B.BasisAt s τ b

def labels (K E ι : Type u) [Field K] [Field E] [CharZero K] [CharZero E] [Fintype ι] :
    (K →ₐ[ℚ] E) → ι → ℤ := fun _ j ↦ (Fintype.equivFin ι j).val

theorem standard [CharZero E] (ht : Inertial.Tate.{u}) (hh : Unlabelled i s)
    (ho : OrdinaryExponents i s) :
    Hodge.graded i (RingHom.id E) s (labels K E ι) := by
  obtain ⟨B,_⟩ := hh (IsAlgClosed.lift : AlgebraicClosure K →ₐ[ℚ] E).toRingHom
  refine ⟨Function.bijective_id,B,fun τ ↦ ?_⟩
  obtain ⟨D,b,hb⟩ := hh τ
  have hi := ordinary_inj ht hb ho
  choose f hf using Inertial.in_range ht hb ho
  have hm : Function.Injective f := by
    intro j k he
    apply hi
    rw [hf,hf,he]
  have hs := (Finite.injective_iff_surjective_of_equiv (Fintype.equivFin ι)).mp hm
  let e := Equiv.ofBijective f ⟨hm,hs⟩
  apply BaseChange.Satake.Cuspidal.LocalWD.Highest.order_basis
    (D.transfer τ B hb) ((Fintype.equivFin ι).trans e.symm)
  intro j
  change b (e.symm _) = ((Fintype.equivFin ι j).val : ℤ)
  rw [hf]
  exact congrArg (fun l : Fin (Fintype.card ι) ↦ (l.val : ℤ)) (e.apply_symm_apply _)


end

section
open Hodge Hodge.TateFixed Hodge.TateFixed.Inertial
variable {E : Type u} [Field E] [IsAlgClosed E] {i : ℤ_[p] →+* E}
    {s : GK K →* GL ι E} {B : CompletionData i}
    {τ : AlgebraicClosure K →+* E} {b : ι → ℤ}
open AtCoefficient.Origin Periods
theorem full_flag {G : Type u} [Group G] (T : G →* GL ι E)
    (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι))
    (h : ∀ g t k, a k < a t → (X.inv * (T g).val * X.val) t k = 0) : Nonempty (FullFlag T) := by
  let S (j : ℕ) := (indices (Fintype.card ι) j).map a.symm.toEmbedding
  have hm (i : ι) (j : ℕ) : i ∈ S j ↔ (a i).val < j :=
    Finset.mem_map_equiv.trans in_indices
  let e := (GeneralLinearGroup.toLin X).toLinearEquiv
  refine ⟨⟨fun j ↦ (axes E (S j)).map e.toLinearMap,?_,?_,?_⟩⟩
  · intro j hj
    rw [e.finrank_map_eq,axes_rank,Finset.card_map,length_indices hj]
  · intro j k hj _
    apply Submodule.map_mono
    intro x hx t ht
    exact hx t (fun h ↦ ht ((hm t k).mpr (((hm t j).mp h).trans_le hj)))
  · intro j _ g y hy
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨(X.inv * (T g).val * X.val) *ᵥ x,?_,?_⟩
    · intro t ht
      rw [mulVec,dotProduct]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ S j
      · rw [h g t k (((hm k j).mp hk).trans_le (le_of_not_gt (mt (hm t j).mpr ht))),zero_mul]
      · rw [hx k hk,mul_zero]
    · change X.val *ᵥ _ = (T g).val *ᵥ (X.val *ᵥ x)
      rw [mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,X.val_inv,Matrix.one_mul,mulVec_mulVec]
end

section
open Hodge Hodge.TateFixed Hodge.TateFixed.Inertial
variable {E : Type u} [Field E] [IsAlgClosed E] {i : ℤ_[p] →+* E}
    {s : GK K →* GL ι E} {B : CompletionData i}
    {τ : AlgebraicClosure K →+* E} {b : ι → ℤ}
theorem flag_up [Algebra H K] (Q : FieldView H K) (j : FractionRing V.D →+* E)
    (ho : OrdinaryExponents i (scalarExtension j r)) : LocalFlag j (r.comp Q.emb) := by
  intro v w hw
  let z : Induction.PointAt H p := ⟨Reduction.below H v.val,Q.pullPrime w,
    (RationalSet.same H v.val).trans (GoodPencil.at_coefficient v),Q.above_below hw⟩
  obtain ⟨X,a,h,_⟩ := ordinary_order.mpr ho z
  exact full_flag _ X a (fun g ↦ h ⟨Q.emb g.val,Q.decomp_down g.property⟩)


end

end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}



theorem point_ext {v w : PointAt K p} (he : v.w = w.w) : v = w := by
  have hv := v.above
  rw [he] at hv
  have he' : v.v = w.v := by
    apply Subtype.ext
    exact SetLike.ext fun a ↦ (hv.2 a).trans (w.above.2 a).symm
  cases v
  cases w
  simp_all only

def lower [Algebra H K] (Q : FieldView H K) (z : PointAt K p) : PointAt H p :=
  ⟨Reduction.below H z.v,Q.pullPrime z.w,
    (RationalSet.same H z.v).trans z.char,Q.above_below z.above⟩

theorem align_point [Algebra H K] (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (Q : FieldView H K)
    (γ : Coefficient.Comparison V.D) (z : PointAt K p) :
    ∃ t, Rational.Position.Aligned Q (Rational.position (lower Q z)) (Rational.position z) t := by
  obtain ⟨g,hg⟩ := (BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.fields M).frobenius H _ _ (lower Q z).above
  let y : Frobenius H := ⟨_,_,g,hg⟩
  have ep : Primes.below y.v = p := (lower Q z).char
  have hu := aligned Q y ep γ
  rw [show upperPoint Q y ep = z from point_ext (Q.transfer_back _)] at hu
  exact hu

def expand (B : Rational.Model p) (E : Type u) [Field E] [Algebra ℚ_[p] E]
    (a : G p) : E ⊗[ℚ_[p]] ULift.{u} B.R →+* E ⊗[ℚ_[p]] ULift.{u} B.R :=
  (ScalarExtension.extend E (Rational.action B a).toAlgHom).toRingHom

theorem expand_mul (B : Rational.Model p) (E : Type u) [Field E] [Algebra ℚ_[p] E]
    (a b : G p) : (expand B E a).comp (expand B E b) = expand B E (a*b) := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y h k => rw [map_add,map_add,h,k]
  | tmul x y =>
    simp only [RingHom.comp_apply,expand,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      ScalarExtension.extend,Algebra.TensorProduct.map_tmul,map_mul]
    rfl

theorem translate (B : Rational.Model p) {E : Type u} [Field E] [Algebra ℚ_[p] E]
    (a b t : G p) (h : t * b = a * t)
    (X : Matrix ι ι E) (Y : GL ι (E ⊗[ℚ_[p]] ULift.{u} B.R))
    (he : (algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R)).mapMatrix X * (expand B E a).mapMatrix Y.val = Y.val) :
    (algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R)).mapMatrix X * (expand B E b).mapMatrix
      ((expand B E t⁻¹).mapMatrix Y.val) = (expand B E t⁻¹).mapMatrix Y.val := by
  have e : b * t⁻¹ = t⁻¹ * a := by
    apply (eq_inv_mul_iff_mul_eq).mpr
    rw [←mul_assoc,h,mul_assoc,mul_inv_cancel,mul_one]
  have f : (expand B E t⁻¹).comp (algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R)) = algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R) :=
    RingHom.ext ((ScalarExtension.extend E (Rational.action.{u} B t⁻¹).toAlgHom).commutes)
  have he' := congrArg (expand B E t⁻¹).mapMatrix he
  rw [map_mul,←RingHom.comp_apply,RingHom.mapMatrix_comp,f,←RingHom.comp_apply,
    RingHom.mapMatrix_comp,expand_mul] at he'
  rw [←RingHom.comp_apply (hnp:=(expand B E b).mapMatrix),RingHom.mapMatrix_comp,expand_mul,e]
  exact he'

theorem crystal_up [Algebra H K] (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (Q : FieldView H K)
    (hr : rationalComparison (Rational.theory Φ hΦ) κ (fun g ↦ (r g).val)) :
    rationalComparison (Rational.theory Φ hΦ) κ (fun g ↦ ((r.comp Q.emb) g).val) := by
  letI := (rationalScalar κ).toAlgebra
  obtain ⟨γ⟩ := comparison_exists V.D
  intro z w hw
  let v : PointAt K p := ⟨z.val,w,GoodPencil.at_coefficient z,hw⟩
  let d := Rational.position (lower Q v)
  let e := Rational.position v
  obtain ⟨t,ht⟩ := align_point M Q γ v
  obtain ⟨Y,hY⟩ := hr (OrdinaryGrading.placeAt (lower Q v)) _ (lower Q v).above
  refine ⟨GeneralLinearGroup.map (expand (Φ p) (FractionRing V.D) t⁻¹) Y,?_⟩
  intro g
  let a : decomp (lower Q v).w := ⟨Q.emb g.val,Q.decomp_down g.property⟩
  exact translate (Φ p) (d.lift a) (e.lift g) t (ht.act (g:=a) (f:=g) rfl)
    ((inc V).mapMatrix (r a.val).val) Y (hY a)

theorem uniform (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (A : Crystalline.Automorphy.{u}) (U : Parameters.{u})
    (ht : Inertial.Tate.{u})
    (hc : rationalComparison (Rational.theory Φ hΦ) κ (fun g ↦ (r g).val))
    (hh : Unlabelled ((Coefficient.base V).comp ((inc V).comp κ))
      (scalarExtension (Coefficient.base V) r))
    (ho : OrdinaryExponents ((Coefficient.base V).comp ((inc V).comp κ))
      (scalarExtension (Coefficient.base V) r)) :
    UniformLocal (Crystalline.theory (Rational.theory Φ hΦ).rings A)
      (Hodge.parameters (adicParameters U)) κ (Coefficient.base V)
      (RingHom.id (Coefficient.Closure V.D)) r := by
  intro N _ _ _ Q
  have h := Hodge.on_extension Q (standard ht hh ho)
  refine ⟨⟨crystal_up M Q hc,labels N (Coefficient.Closure V.D) ι,h,?_⟩,flag_up Q _ ho,
    labels N (Coefficient.Closure V.D) ι,?_,h⟩
  · intro φ i j he
    exact (Fintype.equivFin ι).injective (Fin.ext (Int.ofNat_inj.mp he))
  · exact fun _ ↦ ⟨Fintype.equivFin ι,fun _ ↦ rfl⟩

open RealCohomology OrdinaryGrading PlaceRing

def ComparisonLaw (Φ : Rational.Models) (hΦ : Rational.Valid Φ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (κ : ℤ_[p] →+* V.D) (r : GK K →* GL ι V.D),
    (∀ n, IsLocallyConstant (modLevel r n)) →
    rationalComparison (Rational.theory Φ hΦ) κ (fun g ↦ (r g).val) →
    Unlabelled ((Coefficient.base V).comp ((inc V).comp κ))
      (scalarExtension (Coefficient.base V) r)

theorem families (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (A : Crystalline.Automorphy.{u}) (U : Parameters.{u})
    (B : SinglePlace.Form.Catalogue.{u}) (D : Induction.InductionSpectrum.{u})
    (ht : Inertial.Tate.{u}) (hL : ComparisonLaw.{u} Φ hΦ)
    {Z₀ : ReciprocitySystem.{u}} (hA : CyclotomicNorm Z₀)
    (hB : CrystallineOrdinary (Rational.theory Φ hΦ) Z₀)
    (h : CrystallineFamilies (Rational.theory Φ hΦ) Z₀) :
    PotentialCM.Families (Crystalline.theory (Rational.theory Φ hΦ).rings A)
      (Hodge.parameters (adicParameters U)) := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm (by omega) hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv X N h₁ h₂ H =>
    have hs : S'.Specializations Z := H.all_units hA hB ha
    have hlocal : S'.Local Z (D.real (B.realData D)) := by
      intro F _ _ _ Y hF x hx
      obtain ⟨hb,ho⟩ := hs Y hF x hx
      exact ⟨hb,fun h ↦ ⟨closed_point S'.κ,Function.bijective_id,ordinary_order.mpr (ho h)⟩⟩
    have hproj := Sheaf.project hn hω hu hv (X.lefschetz Z hu h₁) (N.lefschetz Z hv h₂) hlocal
    obtain ⟨line⟩ := hproj.onLine im.out.pos U
    refine .systems V W hV π hπ Z hZ _ (locus line full ?_)
    intro L _ _ _ Q hL' x hx hl
    have hg : ∀ v : atPrime L ℓ, Nonempty (GoodPencil.ReductionAt v.val x m) := by
      intro v
      obtain ⟨t,_⟩ := GoodPencil.at_zero (hl v.val (GoodPencil.at_coefficient v))
        (GoodPencil.degree_unit ha v)
      exact ⟨t⟩
    have hc := (H Q hL' x hx).2.1 hg
    have hw := hL S'.κ _ (S'.levels Z Q x hx) hc
    intro J _ _ _ T
    exact uniform M A U ht hc hw ((hs Q hL' x hx).2 hl) T




end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}



def columns (P : Completed.{u,0} D E) (T : D →* Matrix (Fin n) (Fin n) E) :
    Set (Fin n → P.C) := {x | ∃ j : ℤ, P.homogeneous T j x}

theorem period_basis (h : Submodule.span P.C (columns P T) = ⊤) : ∃ d, P.onSpace T d := by
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent P.C (columns P T)
  let e := Pi.basisFun P.C (Fin n)
  let b := Basis.mk hl (by rw [Subtype.range_val,he,h])
  let f := b.indexEquiv e
  let b' := b.reindex f
  have ha (j : Fin n) : b' j ∈ columns P T := by
    rw [show b' = b.reindex f from rfl,Basis.reindex_apply]
    unfold b
    rw [Basis.mk_apply]
    exact hs (f.symm j).property
  choose a ha using (show ∀ j, ∃ k, P.homogeneous T k (b' j) from ha)
  let X : GL (Fin n) P.C := ⟨e.toMatrix b', b'.toMatrix e,
    e.toMatrix_mul_toMatrix_flip b',b'.toMatrix_mul_toMatrix_flip e⟩
  have hx (i j : Fin n) : X.val i j = b' j i := Pi.basisFun_repr P.C _ _ i
  refine ⟨_,a,rfl,X,?_⟩
  filter_upwards [Filter.eventually_all.mpr ha] with g hg
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,hx,Matrix.mul_apply]
  have he := congrFun (hg j) i
  rw [Pi.smul_apply,smul_eq_mul,mul_comm] at he
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,hx]
  exact he

open Periods.Weil.RationalDescent.HodgeProjection
theorem local_basis {Ψ : Rational.PeriodRings} (hΨ : Rational.StableLaws Ψ)
    (P₁ : PlaceRing.DirectArtin.Family.{u}) (γ : Coefficient.Comparison V.D)
    (z : Frobenius K) (e₀ : Primes.below z.v = p)
    (h : firstFilteredAt Ψ γ z e₀)
    (s : decomp z.w →* Matrix (Fin n) (Fin n) (Closure V.D))
    (hs : letI := Valued.mk' γ.A.valuation; letI := fieldStructure V; finiteSpace ℚ_[p] s)
    (he : potentiallyStable Ψ z e₀ s)
    (a : Closure V.D ≃+* Hodge.TateFixed.A p)
    (ha : ∀ x, a (integralBase V x) = Hodge.TateFixed.base p x) :
    ∃ (B : Cp.{0} p) (w : ℤ → ℕ),
      (completed (Rational.position (placePoint z e₀)).lift a B).onSpace s w := by
  letI := Valued.mk' γ.A.valuation
  letI := fieldStructure V
  have hg : GradedQuotientsAt hΨ P₁ γ z e₀ := rationalFilteredAt.graded (firstFilteredAt.rational γ z e₀ h) hΨ P₁
  obtain ⟨X⟩ := hg s hs he (selectedWeil_finite hΨ P₁ γ he hs)
  let Z := X.full
  letI := Z.scalar
  letI := Z.normal
  obtain ⟨σ,rfl⟩ := WithCriterion.AllGraded.alg_over Z.Y a ha
  obtain ⟨B,⟨T⟩⟩ := Z.graded
  letI := cpBase B
  let f := read (Total.mapE Z.Y B σ) (Equiv.ulift.{u,0} (α:=Fin n)).symm
  refine ⟨B,period_basis ?_⟩
  let P := completed (Rational.position (placePoint z e₀)).lift σ.toRingEquiv B
  let S : Set (Fin n → B.C) := columns P s
  let W := Submodule.span (M:=Fin n → B.C) B.C S
  have hw : Submodule.span B.C (⋃ j, T.form j '' (Z.steps.step j : Set _)) ≤ W.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    change f (T.form j y) ∈ W
    apply Submodule.subset_span
    exact ⟨j,T.weight_at (Rational.position (placePoint z e₀)).fixes_near_one
      Z.realizes σ j y hy⟩
  rw [T.spans] at hw
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := read_onto (Total.mapE Z.Y B σ) Equiv.ulift.{u}.symm x
  exact hw (Submodule.mem_top (x:=y))

def closure_coeff (κ : ℤ_[p] →+* V.D) :
    letI := (rationalScalar κ).toAlgebra
    letI := fieldStructure V
    FractionRing V.D →ₐ[ℚ_[p]] Closure V.D := by
  letI := (rationalScalar κ).toAlgebra
  letI := fieldStructure V
  refine { Coefficient.base V with commutes' := ?_ }
  suffices he : algebraMap ℚ_[p] (Closure V.D) = (Coefficient.base V).comp
    (algebraMap ℚ_[p] (FractionRing V.D)) from fun x ↦ (RingHom.congr_fun he x).symm
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
  ext1 x
  change OrdinaryGrading.coeff (integralBase V) (algebraMap ℤ_[p] ℚ_[p] x) =
    Coefficient.base V (rationalScalar κ (algebraMap ℤ_[p] ℚ_[p] x))
  rw [OrdinaryGrading.coeff,rationalScalar,IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap,Coefficient.unique κ (Coefficient.canonical p V.D).exists.choose]
  rfl

abbrev indexed (w : RootIdeal K) (s : GK K →* GL ι V.D) :=
  Isobaric.reorder (Fintype.equivFin ι) (AtCoefficient.localMatrix w
    (scalarExtension (Coefficient.base V) s))

theorem coeff_space (γ : Coefficient.Comparison V.D)
    {s : GK K →* GL ι V.D} (hc : ∀ n, IsLocallyConstant (modLevel s n)) (w : RootIdeal K) :
    letI := Valued.mk' γ.A.valuation
    letI := fieldStructure V
    finiteSpace ℚ_[p] (indexed w s) := by
  letI := Valued.mk' γ.A.valuation
  letI := fieldStructure V
  let κ := (Coefficient.canonical p V.D).exists.choose
  letI := (rationalScalar κ).toAlgebra
  haveI := finite_extension κ
  let f := closure_coeff κ
  have hf : FiniteDimensional ℚ_[p] f.fieldRange :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField f).toLinearEquiv
  let e := Fintype.equivFin ι
  refine ⟨fun i j ↦ ?_,f.fieldRange,hf,fun g i j ↦
    ⟨inc V ((s g.val).val (e.symm i) (e.symm j)),rfl⟩⟩
  suffices h : Continuous (fun g : GK K ↦ Coefficient.base V
      (inc V ((s g).val (e.symm i) (e.symm j)))) from h.comp continuous_subtype_val
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n,hn⟩ := Coefficient.adic γ U hu _ hx
  refine ⟨_,?_,(hc n).isOpen_fiber (modLevel s n x),rfl⟩
  intro y hy
  exact hn _ (congrArg (fun z ↦ z (e.symm i) (e.symm j)) hy)

open Rational Polynomial
def log_embed (B : Rational.Model p) {L : Type u} [Field L] [Algebra ℚ_[p] L]
    [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L) :
    E ⊗[ℚ_[p]] ULift.{u} B.R →+* Rational.expanded B L :=
  Polynomial.C.comp ((Algebra.TensorProduct.map f (AlgHom.id ℚ_[p] (ULift.{u} B.R))).toRingHom)

theorem log_action {B : Rational.Model p} (L₀ : Rational.Logarithm B)
    {L : Type u} [Field L] [Algebra ℚ_[p] L] [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L)
    (g : Hodge.TateFixed.G p) (x : E ⊗[ℚ_[p]] ULift.{u} B.R) :
    Rational.onLog L₀ L g (log_embed B f x) = log_embed B f (expand B E g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    unfold log_embed Rational.onLog
    rw [RingHom.comp_apply,CharacterPeriods.semistable_constant]
    rfl

theorem embed_invariant {B : Rational.Model p} (L₀ : Rational.Logarithm B)
    {L : Type u} [Field L] [Algebra ℚ_[p] L] [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L)
    (g : Hodge.TateFixed.G p) (X : Matrix ι ι E) (Y : GL ι (E ⊗[ℚ_[p]] ULift.{u} B.R))
    (he : (algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R)).mapMatrix X *
      (expand B E g).mapMatrix Y.val = Y.val) :
    (Polynomial.C.comp (algebraMap L (L ⊗[ℚ_[p]] ULift.{u} B.R))).mapMatrix
      (f.toRingHom.mapMatrix X) * (Rational.onLog L₀ L g).mapMatrix
        ((log_embed B f).mapMatrix Y.val) = (log_embed B f).mapMatrix Y.val := by
  have h := congrArg (log_embed B f).mapMatrix he
  rw [map_mul] at h
  refine Eq.trans ?_ h
  congr 1
  exact Matrix.ext fun i j ↦ log_action L₀ f g (Y.val i j)

def reGL {R S : Type u} [CommRing R] [CommRing S] (e : ι ≃ Fin n) (g : R →+* S) 
    (Y : GL ι R) : GL (Fin n) S :=
  Units.map (reindexAlgEquiv S S e).toMulEquiv.toMonoidHom (GeneralLinearGroup.map g Y)

theorem reGL_mul {R S : Type u} [CommRing R] [CommRing S] (e : ι ≃ Fin n) (g : R →+* S)
    (Y : GL ι R) (M : Matrix ι ι S) (a : S →+* S) 
    (h : M * a.mapMatrix (g.mapMatrix Y.val) = g.mapMatrix Y.val) :
    (reindexAlgEquiv S S e) M * a.mapMatrix (reGL e g Y).val = (reGL e g Y).val := by
  have he := congrArg (reindexAlgEquiv S S e) h
  rw [map_mul] at he
  exact he

open Rational.AtLabel
open scoped Inertial
theorem position_rat {uF : F →+* ℚ} (hf : Function.Injective uF)
    (j : Hodge.TateFixed.A p →+* ℂ) (τ : AlgebraicClosure F →+* Hodge.TateFixed.A p) :
    ∃ t : G p, ∀ y, t ((Rational.position (Inertial.point τ)).globalMap y) = τ y := by
  let v := Inertial.point τ
  let d := Rational.position v
  have hv : finrank ℚ F = 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective (f := uF.toRatAlgHom.toLinearMap) hf
    rw [Module.finrank_self] at h
    exact le_antisymm h (Module.finrank_pos (R:=ℚ) (M:=F))
  have he (a : F) : d.globalMap (algebraMap F _ a) = τ (algebraMap F _ a) := by
    obtain ⟨x,rfl⟩ := Primes.Rational.all_rat hv a
    exact RingHom.congr_fun (RingHom.ext_rat
      ((d.globalMap.comp (algebraMap F _)).comp (algebraMap ℚ F))
      ((τ.comp (algebraMap F _)).comp (algebraMap ℚ F))) x
  have hglobal : (j.comp d.globalMap).comp (algebraMap F _) = (j.comp τ).comp (algebraMap F _) :=
    RingHom.ext fun x ↦ congrArg j (he x)
  obtain ⟨a,ha⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq _ _ hglobal
  let g : GK F := a.symm
  have hg (x) : d.globalMap (actOn g x) = τ x := j.injective (RingHom.congr_fun ha x)
  have hd : g ∈ decomp v.w := by
    intro x
    have hex : Inertial.onInt d.globalMap (applyInt g x) = Inertial.onInt τ x :=
      Subtype.ext (hg x.val)
    rw [← prime_global d]
    exact (congrArg (fun y ↦ y ∈ maximalIdeal (Inertial.O p)) hex).to_iff
  exact ⟨d.lift ⟨g,hd⟩,fun x ↦ (d.onGlobal _ x).trans (hg x)⟩


end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}



open Rational.AtLabel
theorem global_position (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (γ : Coefficient.Comparison V.D)
    (q : Closure V.D ≃+* Hodge.TateFixed.A p)
    (hq : ∀ x, q (integralBase V x) = Hodge.TateFixed.base p x)
    (τ : AlgebraicClosure K →+* Closure V.D) :
    ∃ (v : PointAt K p) (a : Closure V.D ≃+* Hodge.TateFixed.A p),
      (∀ x, a (integralBase V x) = Hodge.TateFixed.base p x) ∧
      ∀ y, a (τ y) = (Rational.position v).globalMap y := by
  letI : NumberField (ULift.{u} ℚ) := NumberField.of_module_finite ℚ _
  letI : Algebra (ULift.{u} ℚ) K :=
    ((algebraMap ℚ K).comp ULift.ringEquiv.toRingHom).toAlgebra
  let Q := FieldView.choose (ULift.{u} ℚ) K
  let j := γ.j.symm.toRingHom.comp q.symm.toRingHom
  let f := q.toRingHom.comp τ
  let τ₀ := f.comp Q.e.toRingEquiv.toRingHom
  let v₀ := Inertial.point τ₀
  obtain ⟨s,hs⟩ := position_rat (F:=ULift.{u} ℚ) (uF:=(ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom) (RingHom.injective _) j τ₀
  obtain ⟨g,hg⟩ := (BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.fields M).frobenius _ _ _ v₀.above
  let z : Frobenius (ULift.{u} ℚ) := ⟨_,_,g,hg⟩
  have e₀ : Primes.below z.v = p := v₀.char
  let v := upperPoint Q z e₀
  let b := Rational.position v
  obtain ⟨t,ht⟩ := aligned Q z e₀ γ
  refine ⟨v,q.trans (s * t).symm.toRingEquiv,?_,?_⟩
  · intro x
    rw [RingEquiv.trans_apply,hq]
    exact (s*t).symm.commutes (algebraMap ℤ_[p] ℚ_[p] x)
  · intro x
    obtain ⟨y,rfl⟩ := Q.e.surjective x
    apply (s*t).symm_apply_eq.mpr
    change f (Q.e y) = s (t (b.globalMap (Q.e y)))
    exact (hs y).symm.trans (congrArg s (ht.onGlobal y).symm)

open Rational.AtLabel
theorem fixes_finite {M : Type u} [Field M] [Algebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (a : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p) :
    ∃ S : Finset (Hodge.TateFixed.A p), ∀ t : G p, (∀ z ∈ S, t z = z) → ∀ z, t (a z) = a z := by
  obtain ⟨b,hb⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℚ_[p] M)
  refine ⟨b.image a,fun t ht ↦ ?_⟩
  have hx : t.toLinearMap.comp a.toLinearMap = a.toLinearMap := by
    apply LinearMap.ext_on hb
    exact fun z hz ↦ ht _ (Finset.mem_image_of_mem _ hz)
  exact fun z ↦ LinearMap.congr_fun hx z

theorem finite_entries (κ : ℤ_[p] →+* V.D)
    (a : Closure V.D ≃+* Hodge.TateFixed.A p)
    (ha : ∀ x, a (integralBase V x) = Hodge.TateFixed.base p x) :
    ∃ S : Finset (Hodge.TateFixed.A p), ∀ t : G p,
      (∀ z ∈ S, t z = z) → ∀ x, t (a (Coefficient.base V (inc V x))) =
        a (Coefficient.base V (inc V x)) := by
  letI := fieldStructure V
  letI := (rationalScalar κ).toAlgebra
  haveI := finite_extension κ
  have eq : a.toRingHom.comp (algebraMap ℚ_[p] (Closure V.D)) =
      algebraMap ℚ_[p] (Hodge.TateFixed.A p) := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    intro x
    change a (OrdinaryGrading.coeff (integralBase V) (algebraMap ℤ_[p] ℚ_[p] x)) = _
    rw [OrdinaryGrading.coeff,IsFractionRing.lift_algebraMap,ha]
    rfl
  let f : Closure V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p :=
    { a.toRingHom with commutes' := RingHom.congr_fun eq }
  obtain ⟨S,hS⟩ := fixes_finite (f.comp (closure_coeff κ))
  exact ⟨S,fun t h x ↦ hS t h (inc V x)⟩

theorem open_under {D' : Type u} [Group D'] (B : Semistable.{u,u} D D' E)
    {A : Type u} [CommRing A]
    (e : ι ≃ Fin n) (s : D →* Matrix (Fin n) (Fin n) E)
    (X : D → Matrix ι ι E) (hs : ∀ t, s t = (reindexAlgEquiv E E e) (X t))
    (g : A →+* B.R) (Y : GL ι A) (hY : ∀ t : D,
      B.i.mapMatrix (X t) * (B.action t).mapMatrix (g.mapMatrix Y.val) = g.mapMatrix Y.val) :
    B.openBasis s := by
  refine ⟨reGL e g Y,Eventually.of_forall fun t ↦ ?_⟩
  unfold PeriodEquation.comparison
  rw [Matrix.mul_one,hs]
  exact reGL_mul e g Y (B.i.mapMatrix (X t)) (B.action t) (hY t)

set_option maxHeartbeats 240000 in
theorem log_point {B : Rational.Model p} (L₀ : Rational.Logarithm B)
    (z : Frobenius K) (e₀ : Primes.below z.v = p)
    {L : Type u} [Field L] [Algebra ℚ_[p] L] [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L)
    (e : ι ≃ Fin n) (X : decomp z.w → Matrix ι ι E)
    (s : decomp z.w →* Matrix (Fin n) (Fin n) L)
    (hs : ∀ t, s t = (reindexAlgEquiv L L e) (f.toRingHom.mapMatrix (X t)))
    (Y : GL ι (E ⊗[ℚ_[p]] ULift.{u} B.R))
    (hY : ∀ t : decomp z.w,
      (algebraMap E (E ⊗[ℚ_[p]] ULift.{u} B.R)).mapMatrix (X t) *
        (expand B E ((Rational.position (placePoint z e₀)).lift t)).mapMatrix Y.val = Y.val) :
    (Rational.basisRing z e₀ L₀ L).openBasis s := by
  refine open_under (Rational.basisRing z e₀ L₀ L) e s
    (fun t ↦ f.toRingHom.mapMatrix (X t)) hs (log_embed B f) Y (fun t ↦ ?_)
  exact embed_invariant L₀ f ((Rational.position (placePoint z e₀)).lift t)
    (X t) Y (hY t)

set_option maxHeartbeats 390000 in
theorem crystalline_stable {Ψ : Rational.PeriodRings} (hΨ : Rational.StableLaws Ψ)
    (z : Frobenius K) (e₀ : Primes.below z.v = p)
    {s : GK K →* GL ι V.D}
    (hc : rationalComparison (Rational.theory Ψ.cris hΨ.fixed.valid) κ (fun g ↦ (s g).val)) :
    potentiallyStable Ψ z e₀ (indexed z.w s) := by
  letI := (rationalScalar κ).toAlgebra
  letI := fieldStructure V
  let v := placePoint z e₀
  let e := Fintype.equivFin ι
  obtain ⟨Y,hY⟩ := hc (OrdinaryGrading.placeAt v) z.w z.frob.1
  let f := closure_coeff κ
  exact log_point (Ψ.log p) z e₀ f e
    (fun t ↦ (inc V).mapMatrix (s t.val).val) (indexed z.w s)
    (fun _ ↦ rfl) Y hY




end PotentialCM
end BUFM.PositiveBG
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}

section
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open Rational.AtLabel
variable {v : PointAt K p} (d : Rational.Position v)
    (a : E ≃+* Hodge.TateFixed.A p) (B : Cp.{0} p)
    {s : GK K →* GL ι E} {w : ι → ℤ}

theorem unindex (z : Frobenius K) (e₀ : Primes.below z.v = p)
    (c : ℤ → ℕ) (h : (completed (Rational.position (placePoint z e₀)).lift a B).onSpace
      (Isobaric.reorder (Fintype.equivFin ι) (AtCoefficient.localMatrix z.w s)) c) :
    ∃ (w : ι → ℤ) (X : GL ι B.C), ∀ᶠ t in 𝓝 (1 : decomp z.w),
      ((emb B).comp a.toRingHom).mapMatrix (s t.val).val *
        (operation B ((Rational.position (placePoint z e₀)).lift t)).toRingHom.mapMatrix X.val =
      X.val * diagonal (fun j ↦ twistFactor B (Rational.position (placePoint z e₀)) t (w j)) := by
  let e := Fintype.equivFin ι
  let d := Rational.position (placePoint z e₀)
  let f := reindexAlgEquiv B.C B.C e.symm
  let P := Rational.completion z e₀ E B a.toRingHom
  change P.onSpace _ _ at h
  obtain ⟨b,_,Y,hY⟩ := h
  refine ⟨b ∘ e,Units.map f.toMulEquiv.toMonoidHom Y,?_⟩
  filter_upwards [hY] with t ht
  have hx := congrArg f ht
  rw [map_mul,map_mul] at hx
  have hd : f (diagonal (fun i ↦ P.factor t (b i))) =
      diagonal (fun i ↦ twistFactor B d t (b (e i))) := by
    simp only [P,cyclotomic_factor]
    exact Matrix.submatrix_diagonal_equiv (fun i ↦ twistFactor B d t (b i)) e
  rw [hd] at hx
  refine Eq.trans ?_ hx
  congr 1
  ext i j
  change _ = ((emb B).comp a.toRingHom) ((s t.val).val (e.symm (e i)) (e.symm (e j)))
  rw [e.symm_apply_apply,e.symm_apply_apply]
  rfl
end

section
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open Rational.AtLabel
variable {v : PointAt K p} (d : Rational.Position v)
    (a : E ≃+* Hodge.TateFixed.A p) (B : Cp.{0} p)
    {s : GK K →* GL ι E} {w : ι → ℤ}

theorem relevel (X : GL ι B.C)
    (h : ∀ᶠ t in 𝓝 (1 : decomp v.w),
      ((emb B).comp a.toRingHom).mapMatrix (s t.val).val *
        (operation B (d.lift t)).toRingHom.mapMatrix X.val =
      X.val * diagonal (fun j ↦ twistFactor B d t (w j))) :
    let C := Inertial.liftCompletion.{u} B
    ∃ Y : GL ι C.C, ∀ᶠ t in 𝓝 (1 : decomp v.w),
      ((emb C).comp a.toRingHom).mapMatrix (s t.val).val *
        (operation C (d.lift t)).toRingHom.mapMatrix Y.val =
      Y.val * diagonal (fun j ↦ twistFactor C d t (w j)) := by
  let C := Inertial.liftCompletion.{u} B
  let f := Inertial.down.{u} B
  let Y := GeneralLinearGroup.map f.symm.toRingHom X
  have hf : Function.Injective (f.toRingHom.mapMatrix : Matrix ι ι C.C → Matrix ι ι B.C) := by
    intro M N he
    exact Matrix.ext fun i j ↦ f.injective (congrFun (congrFun he i) j)
  have hY : f.toRingHom.mapMatrix Y.val = X.val :=
    Matrix.ext fun i j ↦ f.apply_symm_apply (X.val i j)
  refine ⟨Y,?_⟩
  filter_upwards [h] with t ht
  apply hf
  unfold f
  rw [map_mul,map_mul,lower_action,lower_diagonal,hY]
  exact ht
end

section
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open Rational.AtLabel
variable {v : PointAt K p} (d : Rational.Position v)
    (a : E ≃+* Hodge.TateFixed.A p) (B : Cp.{0} p)
    {s : GK K →* GL ι E} {w : ι → ℤ}

theorem near_basis (C : Cp.{u} p) {i : ℤ_[p] →+* E}
    (ha : ∀ x, a (i x) = Hodge.TateFixed.base p x) (hi : AlgebraicAt i)
    (he : ∃ S : Finset (Hodge.TateFixed.A p), ∀ t : G p, (∀ z ∈ S, t z = z) →
      ∀ g i j, t (a ((s g).val i j)) = a ((s g).val i j))
    (Y : GL ι C.C)
    (hY : ∀ᶠ t in 𝓝 (1 : decomp v.w),
      ((emb C).comp a.toRingHom).mapMatrix (s t.val).val *
        (operation C (d.lift t)).toRingHom.mapMatrix Y.val =
      Y.val * diagonal (fun j ↦ twistFactor C d t (w j))) :
    (coefficients a ha hi C).BasisAt s (closureMap a d) w := by
  obtain ⟨T,hT,hg⟩ := d.finite_neighbourhood hY
  obtain ⟨S,hS⟩ := fixes_finite T.val
  obtain ⟨S',hS'⟩ := he
  let D := coefficients a ha hi C
  refine ⟨(S ∪ S').image a.symm,Y,?_⟩
  intro α hα hf hU
  have hα' : ∀ z : ℤ_[p], α (emb C (Hodge.TateFixed.base p z)) =
      emb C (Hodge.TateFixed.base p z) := by
    intro z
    rw [← matches_scalar a ha hi C]
    exact hf z
  obtain ⟨t,rfl⟩ := Hodge.TateFixed.extends_action C α hα hα'
  have ht (z) (hz : z ∈ S ∪ S') : t z = z := by
    have h := hU _ (Finset.mem_image_of_mem _ hz)
    rw [matches_embedding,a.apply_symm_apply] at h
    exact (emb C).injective ((on_base C t z).symm.trans h)
  have hfix := hS' t (fun z hz ↦ ht z (Finset.mem_union_right _ hz))
  obtain ⟨u,hu,rfl⟩ := hg t (hS t (fun z hz ↦ ht z (Finset.mem_union_left _ hz)))
  constructor
  · intro g j k
    exact (on_base C (d.lift u) _).trans (congrArg (emb C) (hfix g j k))
  · intro g h
    have heq : g = u.val := by
      change actOn g = actOn u.val
      apply AlgEquiv.ext
      intro x
      have h' := (h x).symm.trans (on_algebraic a ha hi C d u x)
      exact (closureMap a d).injective (D.i.injective h')
    subst g
    have eq : (fun j ↦ D.i (i (((epsilon K p u.val)^(-w j)).val))) =
        fun j ↦ twistFactor C d u (w j) := by
      funext j
      unfold D twistFactor
      rw [matches_scalar,d.cyclotomic]
    rw [eq]
    exact hu
end

section
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open Rational.AtLabel

theorem global_labels (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (γ : Coefficient.Comparison V.D)
    (τ : AlgebraicClosure K →+* Closure V.D) :
    ∃ (v : PointAt K p) (a : Closure V.D ≃+* Hodge.TateFixed.A p),
      (∀ x, a (integralBase V x) = Hodge.TateFixed.base p x) ∧
      ∀ y, a (τ y) = (Rational.position v).globalMap y := by
  letI := fieldStructure V
  haveI := coefficient_closed V
  let q := IsAlgClosure.equiv ℚ_[p] (Closure V.D) (Hodge.TateFixed.A p)
  refine global_position M γ q.toRingEquiv (fun x ↦ ?_) τ
  have h := q.commutes (algebraMap ℤ_[p] ℚ_[p] x)
  change q (OrdinaryGrading.coeff (integralBase V) (algebraMap ℤ_[p] ℚ_[p] x)) = _ at h
  rw [OrdinaryGrading.coeff,IsFractionRing.lift_algebraMap] at h
  exact h

theorem comparison_law {Ψ : Rational.PeriodRings} (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})
    (hΨ : Rational.StableLaws Ψ) (P₁ : PlaceRing.DirectArtin.Family.{u})
    (h : SemistableInputs.{u} Ψ) :
    ComparisonLaw.{u} Ψ.cris hΨ.fixed.valid := by
  intro p hp K hK hF V hV ι hi hj κ s hs hc τ
  obtain ⟨γ⟩ := comparison_exists V.D
  obtain ⟨v,a,ha,ht⟩ := global_labels M γ τ
  obtain ⟨g,hg⟩ := (BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.fields M).frobenius _ _ _ v.above
  let z : Frobenius K := ⟨_,_,g,hg⟩
  have e₀ : Primes.below z.v = p := v.char
  obtain ⟨B,c,hc'⟩ := local_basis hΨ P₁ γ z e₀ (h.graded γ z e₀)
    (indexed z.w s) (coeff_space γ hs z.w) (crystalline_stable hΨ z e₀ hc) a ha
  let s' := scalarExtension (Coefficient.base V) s
  obtain ⟨w,X,hX⟩ := unindex a B (s:=s') z e₀ c hc'
  obtain ⟨Y,hY⟩ := relevel (Rational.position v) a B (s:=s') (w:=w) X hX
  obtain ⟨S,hS⟩ := finite_entries κ a ha
  have ha' : ∀ x, a (((Coefficient.base V).comp ((inc V).comp κ)) x) = Hodge.TateFixed.base p x := by
    rw [Coefficient.unique κ (Coefficient.canonical p V.D).exists.choose]
    exact ha
  have eτ : τ = closureMap a (Rational.position v) :=
    RingHom.ext fun x ↦ (a.eq_symm_apply.mpr (ht x))
  rw [eτ]
  exact ⟨_,w,near_basis (Rational.position v) a (s:=s') (w:=w)
    (Inertial.liftCompletion B) ha' (closed_point κ)
      ⟨S,fun t h' g i j ↦ hS t h' ((s g).val i j)⟩ Y hY⟩


end

end PotentialCM
end BUFM.PositiveBG
end

