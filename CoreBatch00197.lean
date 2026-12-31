import CoreBatch00154
import Mathlib.NumberTheory.Cyclotomic.Rat
import BUFM.EquivariantWeights
import BUFM.UnitWeights
import BUFM.AbelianTorsion
import CoreBatch00190
import BUFM.CompletedPairs
import CoreBatch00118


-- Positive.UniqueCyclotomicReduction
section



/-! # Unique reduction of the full ring of integers of a prime-power cyclotomic field -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

variable (q : ℕ+) [hq : Fact (Nat.Prime (q : ℕ))] (n : ℕ)
    {K : Type u} [Field K] [CharZero K] [IsCyclotomicExtension {q ^ n} ℚ K]
    {D : Type v} [CommRing D] [IsDomain D] [CharP D q]

include q n in
theorem reduction (a b : 𝓞 K →+* D) : a = b := by
  have h := IsCyclotomicExtension.zeta_spec (q ^ n) ℚ K
  have h1 (f : 𝓞 K →+* D) : f h.integralPowerBasis.gen = 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_gen, ← sub_eq_zero]
    apply pow_eq_zero (n := (q : ℕ)^n)
    rw [sub_pow_char_pow, one_pow, ← map_pow]
    have he : ((q ^ n : ℕ+) : ℕ) = (q : ℕ) ^ n := by simp
    rw [← he, h.toInteger_isPrimitiveRoot.pow_eq_one, map_one, sub_self]
  have hab : a.toIntAlgHom = b.toIntAlgHom :=
    h.integralPowerBasis.algHom_ext ((h1 a).trans (h1 b).symm)
  exact RingHom.ext fun x ↦ DFunLike.congr_fun hab x

end BUFM.Primes.Rational

end
end


-- Positive.DegreeOneCyclotomy
section


/-! # Cyclotomic fields over an arbitrary realization of the rational field -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 1)
include hF

theorem all_rat : Function.Surjective (algebraMap ℚ F) := by
  intro x
  have hx : x ∈ Submodule.span ℚ {(1 : F)} := by
    rw [(finrank_eq_one_iff_of_nonzero _ one_ne_zero).mp hF]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a, by rwa [Algebra.smul_def, mul_one] at ha⟩

theorem over_rat {K : Type v} [Field K] [Algebra F K] [CharZero K]
    (S : Set ℕ+) [h : IsCyclotomicExtension S F K] :
    IsCyclotomicExtension S ℚ K := by
  obtain ⟨h₁,h₂⟩ := (isCyclotomicExtension_iff S F K).mp h
  refine (isCyclotomicExtension_iff S ℚ K).mpr ⟨h₁, fun x ↦ ?_⟩
  let U := Algebra.adjoin ℚ {b : K | ∃ n ∈ S, b ^ (n : ℕ) = 1}
  change x ∈ U
  refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ U)
    (fun _ hy ↦ Algebra.subset_adjoin hy) (fun a ↦ ?_)
    (fun _ _ _ _ hy hz ↦ U.add_mem hy hz) (fun _ _ _ _ hy hz ↦ U.mul_mem hy hz) (h₂ x)
  obtain ⟨a,rfl⟩ := all_rat hF a
  rw [← IsScalarTower.algebraMap_apply]
  exact U.algebraMap_mem a

end BUFM.Primes.Rational

end
end


-- Positive.RationalRootAction
section


/-! # Every power prime to the order occurs over a degree-one base -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F]

theorem power (hF : Module.finrank ℚ F = 1) {m : ℕ} [NeZero m]
    {z : AlgebraicClosure F} (hz : IsPrimitiveRoot z m) {i : ℕ} (hi : i.Coprime m) :
    ∃ g : GK F, actOn g z = z ^ i := by
  haveI := Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  have h := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  have he : Polynomial.aeval z (minpoly ℚ (z ^ i)) = 0 := by
    rw [← (hz.pow_of_coprime i hi).minpoly_eq_cyclotomic_of_irreducible h,
      hz.minpoly_eq_cyclotomic_of_irreducible h, minpoly.aeval]
  obtain ⟨s,hs⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _) he
  let g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
    { s.toRingEquiv with
      commutes' := fun a ↦ by
        obtain ⟨a,rfl⟩ := all_rat hF a
        rw [← IsScalarTower.algebraMap_apply]
        exact s.commutes a }
  exact ⟨g,hs⟩

end BUFM.Primes.Rational

end
end


-- Positive.FiniteCyclotomicInertia
section


/-! # Every finite cyclotomic character is surjective on rational inertia -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

open PadicInt
variable {F : Type u} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]
    {x : Place F} {w : RootIdeal F}

theorem level (hF : Module.finrank ℚ F = 1) (hx : (p : OK F) ∈ x.val)
    (hw : Above w x) (a : ℤ_[p]ˣ) (n : ℕ) :
    ∃ s ∈ inertia w, toZModPow n (epsilon F p s).val = toZModPow n a.val := by
  let q : ℕ+ := ⟨p, hp.out.pos⟩
  haveI : Fact (Nat.Prime (q : ℕ)) := hp
  let K := CyclotomicField (q ^ n) F
  haveI : IsCyclotomicExtension {q ^ n} ℚ K := over_rat hF _
  let V := FieldView.choose F K
  let t := IsCyclotomicExtension.zeta (q ^ n) ℚ K
  have ht : IsPrimitiveRoot t (p ^ n) := by
    rw [← show ((q ^ n : ℕ+) : ℕ) = p ^ n from PNat.pow_coe q n]
    exact IsCyclotomicExtension.zeta_spec (q ^ n) ℚ K
  have hz := ht.map_of_injective V.subfield.injective
  have hi : (toZModPow n a.val).val.Coprime (p ^ n) :=
    ZMod.val_coe_unit_coprime (n := p ^ n) (Units.map (toZModPow (p := p) n).toMonoidHom a)
  obtain ⟨r,hr⟩ := power hF hz hi
  haveI := hw.1
  haveI : CharP (AInt F ⧸ w) q := by
    change CharP (AInt F ⧸ w) p
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (Ideal.Quotient.mk w),
      Ideal.Quotient.eq_zero_iff_mem]
    exact (above_nat hw p).mp hx
  obtain ⟨s,hs,he⟩ := correct V hw.1 (reduction q n) r
  refine ⟨s,hs,?_⟩
  let u := MulSemiringAction.toRingAut (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (AlgebraicClosure F) s
  have hs' : actOn s (V.subfield t) =
      V.subfield t ^ (toZModPow n (epsilon F p s).val).val :=
    CyclotomicCharacter.spec p u _ (n := n) hz.pow_eq_one
  have h := distinguish hz (NeZero.pos _) (hs'.symm.trans ((he t).trans hr))
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h

end BUFM.Primes.Rational

end
end


-- Positive.FreePull
section


/-! # Freeness passes from the coarser level to every flag above it -/
noncomputable section
namespace BUFM.Control
open MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {Δ X Y Z : Type u} [Group Δ] [MulAction Δ X] [MulAction Δ Y] [Fintype Z]

omit [Fintype Z] in
theorem Fibres.free_above (F : Fibres Δ X Y Z) (h : Free Δ X) : Free Δ Y := by
  intro y a b he
  apply h (F.π y)
  exact (F.trans a y).symm.trans ((congrArg F.π he).trans (F.trans b y))

end BUFM.Control

end
end


-- Positive.IntegralGrade
section



/-! # Integral triangular characters factor through the pro-p abelianization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Tame Pattern
variable {G ι R : Type u} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    {p a : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    {o : Index ι} {r : G →* GL ι R} {x y : G}
local notation "𝔪" => maximalIdeal R

theorem equal_grade (hxy : EquivalentAt p x y) (hr : TrivialLift r)
    (h : ∀ g, On (upper (rankOf o)) (r g).val) (i : ι) : (r x).val i i = (r y).val i i := by
  apply Patch.eq_of_precisions 𝔪
  intro n
  haveI := finite_lower (R := R) n
  let f := ((πn 𝔪 n).toMonoidHom.comp (AtP.grade h i)).toHomUnits
  have hp : IsPGroup p f.range := by
    rintro ⟨_,z,rfl⟩
    have hm : reduceGL 𝔪 n (r z) ∈ small ι R n := ⟨_,hr.2 z,rfl⟩
    obtain ⟨k,hk⟩ := small_p (p := p) n ⟨_,hm⟩
    refine ⟨k,Subtype.ext (Units.ext ?_)⟩
    change (f z ^ p^k).val = 1
    rw [← map_pow]
    change (reduceGL 𝔪 n (r (z ^ p^k))).val i i = 1
    rw [map_pow,map_pow,show reduceGL 𝔪 n (r z) ^ p^k = 1 from congrArg Subtype.val hk,
      Units.val_one,one_apply_eq]
  have hc : IsLocallyConstant f.rangeRestrict := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦ ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hr.1 n) z] with w hw
    exact Subtype.ext (Units.ext (congrArg (fun M ↦ M.val i i)
      (show reduceGL 𝔪 n (r w) = reduceGL 𝔪 n (r z) from hw)))
  exact congrArg (fun z : f.range ↦ z.val.val) (hxy hp f.rangeRestrict hc)

end BUFM.PositiveBG

end
end


-- Positive.InitialInertia
section


/-! # Triviality on the Demushkin torsion coordinate at the initial point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Tame Pattern
variable {G ι R : Type u} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
    {p a : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    {o : Index ι} {r : G →* GL ι R} {x y : G}

/-- The free abelian coordinates include the unramified factor.
The two characters are the multiplier correction and inverse cyclotomy. -/
structure InitialInertia (A : AtP p G) (o : Index ι) (r : G →* GL ι R) where
  I : Type u
  [inertia : Group I]
  D : Type u
  [torsion : CommGroup D]
  E : Type u
  [free : CommGroup E]
  σ : I →* G
  into : ∀ z, A.inInertia (σ z)
  maps : Reciprocity p σ D E
  ξ : E →* Rˣ
  ε : E →* Rˣ
  infinite : ∃ z, ¬ IsOfFinOrder (ε (maps.ab (σ z)).2)
  stable : ∀ g, On (upper (rankOf o)) (r g).val
  ordered : ∀ z j, (r (σ z)).val j j =
    (ξ (maps.ab (σ z)).2 * ε (maps.ab (σ z)).2 ^ (o j).val).val

attribute [instance] InitialInertia.inertia InitialInertia.torsion InitialInertia.free

variable {a₀ : ℕ} {A : AtP p G}
theorem InitialInertia.standard (a : InitialInertia A o r) (hr : TrivialLift r)
    (hq : A.q ∣ p^a₀) : A.Standard o r := by
  refine ⟨hr,a.stable,fun i ↦ ?_⟩
  rw [equal_grade (a.maps.root_lift (AtP.gen_torsion hq)) hr a.stable i,
    a.ordered,a.maps.read]
  simp

end BUFM.PositiveBG

end
end


-- Positive.SelectCoefficients
section


/-! # Selecting finitely many coefficients from an infinite family -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

variable [IsNoetherianRing R]

theorem select_finitely {T : Type v} (a : T → R) :
    ∃ t : Finset T, Ideal.span (Set.range a) ≤ Ideal.span (a '' (t : Set T)) := by
  classical
  let sp (x : R) := Submodule.span R ({x} : Set R)
  let A := Set.range a
  have he : Ideal.span A = sSup (sp '' A) := by
    rw [sSup_eq_iSup, iSup_image, ← Submodule.span_eq_iSup_of_singleton_spans]
    rfl
  have h := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (Ideal.span A))
  obtain ⟨b,hb,hs⟩ := h (sp '' A) he.le
  obtain ⟨t,ht,rfl⟩ := Finset.subset_set_image_iff.mp hb
  have ht' : (t : Set R) ⊆ a '' Set.univ := by simpa using ht
  obtain ⟨u,_,hu⟩ := Finset.subset_set_image_iff.mp ht'
  refine ⟨u,le_trans hs ?_⟩
  rw [Finset.sup_image,Function.id_comp,Finset.sup_eq_iSup,← Finset.coe_image,hu]
  exact iSup_le fun i ↦ iSup_le fun hi ↦ Ideal.span_mono (Set.singleton_subset_iff.mpr hi)

variable [IsLocalRing R] [IsLocalRing W] {w : W →+* R}
def adjusted (w : W →+* R) (d : R → W) (x : R) : R := x - w (d x)
def cutIdeal {T : Type v} (w : W →+* R) (d : R → W) (a : T → R) : Ideal R :=
  Ideal.map w (maximalIdeal W) ⊔ Ideal.span (Set.range (adjusted w d ∘ a))

omit [IsNoetherianRing R] [IsLocalRing W] in
theorem centre_choice (h : Function.Surjective ((residue R).comp w)) :
    ∃ d : R → W, ∀ x, adjusted w d x ∈ maximalIdeal R := by
  choose d hd using fun x ↦ h (residue R x)
  refine ⟨d,fun x ↦ (residue_eq_zero_iff _).mp ?_⟩
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr (hd x).symm)

end BUFM.PositiveBG.Deformation

end
end


-- Positive.CutCoefficients
section



/-! # Cutting out the central fibre for the chosen coefficients -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open TameGeometry Series
variable [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    {d : R → W} {T : Type v} {a : T → R} 

theorem cut_proper (hd : ∀ x, adjusted w d x ∈ maximalIdeal R) (a : T → R) :
    cutIdeal w d a ≠ ⊤ := by
  apply ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
  apply sup_le (Curves.map_local w)
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ hd (a i))

omit [IsLocalHom w] [IsLocalRing R] in
theorem cut_to_field {q : R →+* B} (hq : cutIdeal w d a ≤ RingHom.ker q) :
    ∃ j : ResidueField W →+* B, (∀ x, q (w x) ∈ Set.range j) ∧
      ∀ i, q (a i) ∈ Set.range j := by
  let j : ResidueField W →+* B := Ideal.Quotient.lift (maximalIdeal W) (q.comp w)
    (fun _ hx ↦ RingHom.mem_ker.mp ((show Ideal.map w (maximalIdeal W) ≤ RingHom.ker q from
      le_trans le_sup_left hq) (Ideal.mem_map_of_mem w hx)))
  refine ⟨j,fun x ↦ ⟨residue W x,rfl⟩,fun i ↦ ⟨residue W (d (a i)),?_⟩⟩
  have he : q (a i - w (d (a i))) = 0 :=
    RingHom.mem_ker.mp ((show Ideal.span (Set.range (adjusted w d ∘ a)) ≤
      RingHom.ker q from le_trans le_sup_right hq) (Ideal.subset_span (Set.mem_range_self i)))
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

theorem finite_control [IsNoetherianRing R] (hd : ∀ x, adjusted w d x ∈ maximalIdeal R)
    (a : T → R) : ∃ t : Finset T, ∀ S : Subring R, (∀ x, w x ∈ S) →
      (∀ i ∈ t, a i ∈ S) → cutIdeal w d a ≤ extended S := by
  obtain ⟨t,ht⟩ := select_finitely (adjusted w d ∘ a)
  have add (S : Subring R) {x : R} (h : x ∈ S) (hc : x ∈ maximalIdeal R) : x ∈ extended S :=
    Ideal.mem_map_of_mem S.subtype (show (⟨x,h⟩: S) ∈ centres S from hc)
  refine ⟨t,fun S hw ha ↦ sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (ht.trans ?_)⟩
  · exact fun x hx ↦ add _ (hw x) (map_nonunit w x hx)
  apply Ideal.span_le.mpr
  rintro x ⟨i,hi,rfl⟩
  exact add _ (S.sub_mem (ha i hi) (hw _)) (hd _)

end BUFM.PositiveBG.Deformation

end
end


-- Positive.FiniteClosedImage
section


/-! # Torsion at the residue-characteristic places on the closed fibre -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open TameGeometry Series
variable [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    {d : R → W} {T : Type v} {a : T → R} 

variable {K : Type v} [Field K] [NumberField K] {S : Set (Place K)}
    {r : GK K →* GLn n R}

def sources (K : Type v) [Field K] (p : ℕ) : Set (GK K) :=
  {g | ∃ (v : Place K), (p : OK K) ∈ v.val ∧ ∃ w, Above w v ∧ InertiaAt w g}

def coeffs (p : ℕ) (r : GK K →* GLn n R) (z : sources K p × ℕ) :=
  (r z.1.val).val.charpoly.coeff z.2

omit [IsLocalHom w] [NumberField K] [IsLocalRing R] in
theorem fibre_torsion [Finite (ResidueField W)] [Nontrivial B] {q : R →+* B}
    (hq : cutIdeal w d (coeffs p r) ≤ RingHom.ker q) :
    TorsionAt p (change q r) := by
  obtain ⟨j,_,hj⟩ := cut_to_field hq
  intro v hv z hz g hg
  apply from_coefficients j
  intro i
  change ((r g).val.map q).charpoly.coeff i ∈ _
  rw [Matrix.charpoly_map,Polynomial.coeff_map]
  exact hj (⟨g,v,hv,z,hz,hg⟩,i)

omit [IsLocalHom w] in
theorem closed_radical [Finite (ResidueField W)] [Fact p.Prime] [CharP (ResidueField W) p]
    (C : Burnside.{v,u}) (H : Torsion.{v,u}) (h : OverRing w) (hn : 0 < n)
    (hS : S.Finite) (hr : AdicContinuous r) (hu : UnramifiedOutside S r)
    (hi : ResiduallyAbsolutelyIrreducible r) (hl : UniqueLifts w r)
    (hp : cutIdeal w d (coeffs p r) ≠ ⊤) :
    maximalIdeal R ≤ (cutIdeal w d (coeffs p r)).radical := by
  let I := cutIdeal w d (coeffs p r)
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hiq : RingHom.ker q = I := Ideal.mk_ker
  haveI := Ideal.Quotient.nontrivial hp
  haveI := IsLocalRing.of_surjective' q hq
  haveI := IsLocalHom.of_surjective q hq
  obtain ⟨hno,hco,hfin,_⟩ := h.quotient hq
  obtain ⟨j,hj,_⟩ := cut_to_field hiq.ge
  haveI := CharP.of_ringHom_of_ne_zero j p (Fact.out : p.Prime).ne_zero
  haveI := CharP.of_ringHom_of_ne_zero ((residue _).comp j) p (Fact.out : p.Prime).ne_zero
  have Hq : Coefficients (R ⧸ I) p := ⟨Fact.out,hno,hco,hfin,inferInstance,
    1,by decide,by rw [pow_one,CharP.cast_eq_zero _ p]⟩
  have hf := H K p n hn _ Hq S hS (change q r) (change_continuous hr (Curves.map_local q))
    (change_ramification _ hu) (fibre_torsion hiq.ge)
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  change maximalIdeal R ≤ I.radical
  rw [← hiq]
  exact closed_fibre (p := p) C hi hl hq hj hf

end BUFM.PositiveBG.Deformation

end
end


-- Positive.InertiaFiniteness
section


/-! # Finiteness over finitely many inertia polynomials -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open TameGeometry Series
variable [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    {d : R → W} {T : Type v} {a : T → R} 

variable {K : Type v} [Field K] [NumberField K] {S : Set (Place K)}
    {r : GK K →* GLn n R}

variable [Finite (ResidueField W)] [Fact p.Prime] [CharP (ResidueField W) p]

theorem inertia_finiteness (C : Burnside.{v,u}) (H : Torsion.{v,u}) (h : OverRing w)
    (hn : 0 < n) (hS : S.Finite) (hr : AdicContinuous r) (hu : UnramifiedOutside S r)
    (hi : ResiduallyAbsolutelyIrreducible r) (hl : UniqueLifts w r) :
    ∃ t : Finset (sources K p), ∀ U : Subring R, ClosedAt U.toAddSubgroup →
      (∀ x, w x ∈ U) → (∀ g ∈ t, ∀ i, (r g.val).val.charpoly.coeff i ∈ U) →
        Module.Finite U R := by
  classical
  haveI := h.noeth
  haveI := h.complete
  haveI := h.finite
  obtain ⟨d,hd⟩ := centre_choice h.onto
  obtain ⟨t,ht⟩ := finite_control hd (coeffs p r)
  have hj := closed_radical C H h hn hS hr hu hi hl (cut_proper hd (coeffs p r))
  refine ⟨t.image Prod.fst,fun U hc hw ha ↦ finite_over_closed hc ?_⟩
  apply le_trans hj
  exact Ideal.radical_mono (ht U hw (fun z hz ↦ ha z.1 (Finset.mem_image_of_mem _ hz) z.2))

theorem local_finiteness (C : Burnside.{v,u}) (H : Torsion.{v,u}) (h : OverRing w)
    (hn : 0 < n) (hS : S.Finite) (hr : AdicContinuous r) (hu : UnramifiedOutside S r)
    (hi : ResiduallyAbsolutelyIrreducible r) (hl : UniqueLifts w r)
    [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
    [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b]
    (hw : ∀ x, w x ∈ b.range)
    (ha : ∀ g ∈ sources K p, ∀ i, (r g).val.charpoly.coeff i ∈ b.range) : b.Finite := by
  haveI := h.noeth
  haveI := h.complete
  haveI := h.finite
  obtain ⟨d,hd⟩ := centre_choice h.onto
  obtain ⟨t,ht⟩ := finite_control hd (coeffs p r)
  have hj := closed_radical C H h hn hS hr hu hi hl (cut_proper hd (coeffs p r))
  apply Series.finite_radical
  apply hj.trans
  apply Ideal.radical_mono
  apply (ht b.range hw fun z _ ↦ ha _ z.1.prop z.2).trans
  apply Ideal.map_le_iff_le_comap.mpr
  rintro ⟨x,y,rfl⟩ hx
  exact Ideal.mem_map_of_mem _ (show y ∈ maximalIdeal B from
    fun he ↦ hx (he.map b))

end BUFM.PositiveBG.Deformation

end
end


-- Positive.AwayFiniteness
section


/-! # Finiteness over the Witt ring in the unramified case -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open TameGeometry Series
variable [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    {d : R → W} {T : Type v} {a : T → R} 

variable {K : Type v} [Field K] [NumberField K] {S : Set (Place K)}
    {r : GK K →* GLn n R}

variable [Finite (ResidueField W)] [Fact p.Prime] [CharP (ResidueField W) p]

theorem away_finiteness (C : Burnside.{v,u}) (H : Torsion.{v,u}) (h : OverRing w)
    (hn : 0 < n) (hS : S.Finite) (hs : Away S p) (hr : AdicContinuous r)
    (hu : UnramifiedOutside S r) (hi : ResiduallyAbsolutelyIrreducible r)
    (hl : UniqueLifts w r) [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W] :
    w.Finite := by
  apply local_finiteness (p := p) C H h hn hS hr hu hi hl _ (fun x ↦ ⟨x,rfl⟩)
  rintro g ⟨v,hv,z,hz,hg⟩ i
  rw [hu v (fun h ↦ hs v h hv) z hz g hg]
  refine ⟨(1 : Matrix (Fin n) (Fin n) W).charpoly.coeff i,?_⟩
  rw [← Polynomial.coeff_map,← Matrix.charpoly_map]
  simp

end BUFM.PositiveBG.Deformation

end
end


-- Positive.FiniteSpecialization
section


/-! # Every positive-characteristic specialization of a finite Witt algebra is finite -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

variable [IsLocalRing W] [IsNoetherianRing W] [Finite (ResidueField W)]
    {w : W →+* R} {A : Type w} [CommRing A]

theorem finite_map (hp : maximalIdeal W = Ideal.span {(p : W)})
    (hw : w.Finite) (f : R →+* A) {e : ℕ} (ha : (p : A)^e = 0) :
    Finite f.range := by
  haveI : Finite (W ⧸ maximalIdeal W) := ‹Finite (ResidueField W)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal W)) e
  let b := f.rangeRestrict.comp w
  have hker : maximalIdeal W ^ e ≤ RingHom.ker b := by
    rw [hp,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    apply Subtype.ext
    change f (w ((p:W)^e)) = (0:A)
    rw [map_pow,map_natCast,map_pow,map_natCast,ha]
  let g := Ideal.Quotient.lift _ b fun x hx ↦ RingHom.mem_ker.mp (hker hx)
  have hg : g.Finite := RingHom.Finite.of_comp_finite
    (f := Ideal.Quotient.mk (maximalIdeal W ^ e))
    (show b.Finite from (RingHom.Finite.of_surjective _ f.rangeRestrict_surjective).comp hw)
  letI := g.toAlgebra
  haveI : Module.Finite (W ⧸ maximalIdeal W ^ e) f.range := hg
  exact Module.finite_of_finite (W ⧸ maximalIdeal W ^ e)

theorem finite_specialization (hp : maximalIdeal W = Ideal.span {(p : W)})
    (hw : w.Finite) (f : R →+* A) {e : ℕ} (ha : (p : A)^e = 0)
    (ρ : G →* GLn n R) {r : G →* GLn n A} (U : GLn n A)
    (he : ∀ x, U * r x = change f ρ x * U) : (Set.range r).Finite := by
  haveI := finite_map hp hw f ha
  apply (Set.finite_range (fun X : GLn n f.range ↦
    U⁻¹ * GeneralLinearGroup.map f.range.subtype X * U)).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨change f.rangeRestrict ρ x,?_⟩
  change U⁻¹ * change f ρ x * U = r x
  rw [mul_assoc,← he,inv_mul_cancel_left]

end BUFM.PositiveBG.Deformation

end
end


-- Positive.AllConsequences
section



/-! # The finite-image statements and the inertia and local algebra corollaries -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open TameGeometry Series
variable {K W R : Type u} [Field K] [NumberField K] [CommRing W] [CommRing R]
    [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    [Finite (ResidueField W)] {n p : ℕ} [Fact p.Prime] [CharP (ResidueField W) p]
    {S : Set (Place K)} {r : GK K →* GLn n R}

/-- The ring-theoretic conclusions for a representative of the universal
strict deformation. Only the uniqueness part of universality is needed. -/
structure Consequences (w : W →+* R) (r : GK K →* GLn n R) (S : Set (Place K))
    (p : ℕ) : Prop where
  inertia : ∃ t : Finset (sources K p), ∀ U : Subring R, ClosedAt U.toAddSubgroup →
    (∀ x, w x ∈ U) → (∀ g ∈ t, ∀ i, (r g.val).val.charpoly.coeff i ∈ U) →
    Module.Finite U R
  local_algebra : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b],
    (∀ x, w x ∈ b.range) → (∀ g ∈ sources K p, ∀ i, (r g).val.charpoly.coeff i ∈ b.range) →
      b.Finite
  away : Away S p → w.Finite

theorem consequences [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W]
    (H : Torsion.{u,u}) (h : OverRing w)
    (hn : 0 < n) (hS : S.Finite) (hr : AdicContinuous r) (hu : UnramifiedOutside S r)
    (hi : ResiduallyAbsolutelyIrreducible r) (hl : UniqueLifts w r) :
    Consequences w r S p where
  inertia := inertia_finiteness Density.absolute H h hn hS hr hu hi hl
  local_algebra _ _ _ _ _ _ b _ := local_finiteness Density.absolute H h hn hS hr hu hi hl b
  away hs := away_finiteness Density.absolute H h hn hS hs hr hu hi hl

/-- The complete output of the arithmetic argument, including its
implication for universal deformation rings. -/
structure Statements.{a} : Prop where
  torsion : Torsion.{a,a}
  unramified : Unramified.{a,a}
  ring : ∀ {K W R : Type a} [Field K] [NumberField K] [CommRing W] [CommRing R]
    [IsLocalRing R] [IsLocalRing W] {w : W →+* R} [IsLocalHom w]
    [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W]
    [Finite (ResidueField W)] {n p : ℕ} [Fact p.Prime] [CharP (ResidueField W) p]
    {S : Set (Place K)} {r : GK K →* GLn n R}, OverRing w →
    0 < n → S.Finite → AdicContinuous r → UnramifiedOutside S r →
    ResiduallyAbsolutelyIrreducible r → UniqueLifts w r → Consequences w r S p

theorem all_statements (H : Torsion.{u,u}) : Statements.{u} :=
  ⟨H, PositiveBG.away H, consequences H⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.StrictEquivalenceTestedOnFiniteCoefficientRings
section


/-! # The uniqueness of a coefficient map on finite test objects -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

def UniqueOnFinite (w : W →+* R) (ρ : G →* GLn n R) : Prop :=
  ∀ (D : Type u) [CommRing D] [IsLocalRing D] [Finite D]
     (q : R →+* D), Function.Surjective q →
  ∀ (f g : R →+* D) [IsLocalHom f] [IsLocalHom g],
    (∀ x, f (w x) = q (w x)) → (∀ x, g (w x) = q (w x)) →
    (∀ x, residue D (f x) = residue D (q x)) →
    (∀ x, residue D (g x) = residue D (q x)) →
    ∀ U : GLn n D, GeneralLinearGroup.map (residue D) U = 1 →
    (∀ t, change f ρ t * U = U * change g ρ t) → f = g


variable [IsLocalRing B] {w : W →+* R} {q f g : R →+* B}
    [IsLocalHom f] [IsLocalHom g] {D : Type u} [CommRing D] [IsLocalRing D]

theorem UniqueOnFinite.push (h : UniqueOnFinite w ρ)
    (hq : Function.Surjective q)
    (hf : ∀ x, f (w x) = q (w x)) (hg : ∀ x, g (w x) = q (w x))
    (hr : ∀ x, residue B (f x) = residue B (q x))
    (hs : ∀ x, residue B (g x) = residue B (q x))
    (U : GLn n B) (hu : GeneralLinearGroup.map (residue B) U = 1)
    (he : ∀ t, change f ρ t * U = U * change g ρ t)
    [Finite D] (π : B →+* D) [IsLocalHom π] (hπ : Function.Surjective π) :
    π.comp f = π.comp g := by
  refine h D (π.comp q) (hπ.comp hq) _ _ (fun x ↦ congrArg π (hf x))
    (fun x ↦ congrArg π (hg x)) ?_ ?_ (GeneralLinearGroup.map π U) ?_ ?_
  · intro x
    simp only [RingHom.comp_apply,← ResidueField.map_residue,hr]
  · intro x
    simp only [RingHom.comp_apply,← ResidueField.map_residue,hs]
  · have h₁ := congrArg (GeneralLinearGroup.map (ResidueField.map π)) hu
    rw [map_one] at h₁
    refine Eq.trans ?_ h₁
    apply Units.ext
    ext i j
    exact (ResidueField.map_residue π (U.val i j)).symm
  intro t
  have h₁ := congrArg (GeneralLinearGroup.map π) (he t)
  rw [map_mul,map_mul] at h₁
  exact h₁

end BUFM.PositiveBG.Deformation

end
end


-- Positive.MazurUniquenessOnFiniteTestsImpliesUniquenessOnCompleteQuotients
section


/-! # From finite test algebras to complete quotients by separatedness -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000


variable {w : W →+* R}

theorem UniqueOnFinite.complete (h : UniqueOnFinite w ρ) : UniqueLifts w ρ := by
  intro D _ _ _ _ hD q hq f g _ _ hf hg hr hs U hu he
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I:=maximalIdeal D)
  intro k
  rw [SModEq.sub_mem,sub_zero]
  have hc : f x - g x ∈ (maximalIdeal D)^k := by
    by_cases hk : k = 0
    · simp [hk]
    let J := (maximalIdeal D)^k
    let π := Ideal.Quotient.mk J
    have hj : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top
      (Ideal.pow_le_self hk)
    letI := Ideal.Quotient.nontrivial hj
    letI : Finite (D ⧸ maximalIdeal D) := hD
    letI : Finite (D ⧸ J) := Ideal.finite_quotient_pow
      (IsNoetherian.noetherian (maximalIdeal D)) k
    letI : IsLocalHom π := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    letI := IsLocalRing.of_surjective π Ideal.Quotient.mk_surjective
    have e := h.push hq hf hg hr hs U hu he π Ideal.Quotient.mk_surjective
    exact (Ideal.Quotient.eq (I:=J)).mp (DFunLike.congr_fun e x)
  have h' : (f x - g x) • (1 : D) ∈
      ((maximalIdeal D)^k • ⊤ : Submodule D D) :=
    Submodule.smul_mem_smul hc Submodule.mem_top
  simpa only [smul_eq_mul,mul_one] using h'

end BUFM.PositiveBG.Deformation

end
end
