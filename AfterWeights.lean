import Thm13Potential



/-! # Local degree constraints under an arbitrary extension

Copying a list of primes is unnecessary. The flag construction only uses
the sum of the local degrees in each part. The tower formula, including
ramification and inertia separately, preserves equal sums.
-/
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

def EqualMass {S : Type u} (m : ℕ) (d : S → ℕ) : Prop :=
  ∃ (_ : Fintype S) (f : S → Fin m) (c : ℕ), ∀ j, ∑ i, (if f i = j then d i else 0) = c

open GeneralBUFM GeneralBUFM.Node
theorem EqualMass.split {d : T → ℕ} (h : EqualMass m d) :
    ∃ (f : T → Fin m) (c : ℕ), ∀ j, ∑ i, (if f i = j then d i else 0) = c := by
  rename_i ft
  obtain ⟨a,f,c,hc⟩ := h
  have eq : a = ft := Subsingleton.elim _ _
  subst a
  exact ⟨f,c,hc⟩

theorem EqualMass.of_copies {S : Type u} {d : S → ℕ}
    (h : Sites.Copies m d) : EqualMass m d := by
  obtain ⟨k,e,he⟩ := h
  letI := Fintype.ofEquiv _ e
  cases m with
  | zero => exact ⟨inferInstance,fun s ↦ (e.symm s).1,0,fun i ↦ Fin.elim0 i⟩
  | succ n =>
    refine ⟨inferInstance,fun s ↦ (e.symm s).1,∑ j, d (e (0,j)),fun i ↦ ?_⟩
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [e.symm_apply_apply]
    rw [Finset.sum_comm]
    simpa using Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ ↦ he i 0 j)

theorem EqualMass.transfer {S : Type u} {d : T → ℕ} {r : S → ℕ}
    (h : EqualMass m d) (e : S ≃ T) (he : ∀ i, r i = d (e i)) : EqualMass m r := by
  letI := Fintype.ofEquiv _ e.symm
  obtain ⟨f,c,hc⟩ := h.split
  refine ⟨inferInstance,f ∘ e,c,fun j ↦ ?_⟩
  simp_rw [he]
  exact (Equiv.sum_comp e (fun i ↦ if f i = j then d i else 0)).trans (hc j)

theorem EqualMass.allocate {d : T → ℕ} (hn : required ι ω ≤ m)
    (h : EqualMass m d)
    (hb : m * threshold (Fintype.card (Rows ι ω)) (Fintype.card T) ≤ ∑ i, d i) :
    ∃ (t : T → Option (Tag ι ω)) (gap : ℕ),
      Mass t d ∧ (gap : ℤ) ≤ 2 * Lattice.weight t d none ∧ Large (Rows ι ω) T gap := by
  have hm : 0 < m := by
    cases m with
    | zero => simp [required] at hn
    | succ n => omega
  obtain ⟨f,c,hc⟩ := h.split
  have hw (j) : Lattice.weight f d j = (c : ℤ) := by
    rw [Lattice.weight,Finset.sum_filter,←hc]
    push_cast
    rfl
  have hs : (∑ i, d i) = m * c := by
    rw [← Finset.sum_fiberwise _ f,Finset.sum_congr rfl
      (fun i _ ↦ (Finset.sum_filter _ _).trans (hc i)),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [hs] at hb
  obtain ⟨ha,h₀⟩ := distributes_mass hn _ _ hw
  exact ⟨_,2*c,ha,by rw [h₀];simp,Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left hb hm)⟩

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
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open NumberField UniqueFactorizationMonoid
variable [Algebra L K]

def downPrime (L : Type u) [Field L] [NumberField L] [Algebra L K] (y : atPrime K p) :
    atPrime L p := ⟨Reduction.below L y.val,
  (not_iff_not.mp Primes.below_ne).mp ((RationalSet.same L y.val).trans (GoodPencil.at_coefficient y))⟩

theorem fibre_sum [Fintype (atPrime K p)] (v : atPrime L p) :
    ∑ y ∈ Finset.univ.filter (fun y : atPrime K p ↦ downPrime L y = v), relative v.val y.val =
      finrank L K := by
  haveI : (idealOf v.val).IsMaximal := res_max _
  let a := algebraMap (𝓞 L) (𝓞 K)
  rw [← Ideal.sum_ramification_inertia (𝓞 K) (idealOf v.val) L K v.val.property.2]
  refine Finset.sum_bij (fun y _ ↦ idealOf y.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    have he := (Finset.mem_filter.mp hy).2
    have hm : Ideal.map a (idealOf v.val) ≤ idealOf y.val := by
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (congrArg (fun x : atPrime L p ↦ idealOf x.val) he.symm)
    rw [Multiset.mem_toFinset,factors_eq_normalizedFactors]
    have hn : Ideal.map a (idealOf v.val) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot
      (show idealOf v.val ≠ ⊥ from v.val.property.2)
    exact (Ideal.mem_normalizedFactors_iff hn).mpr ⟨y.val.property.1,hm⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext (Subtype.ext he)
  intro Y hY
  have hY' := Multiset.mem_toFinset.mp hY
  have hy : Prime Y := prime_of_factor Y hY'
  let y : Place K := ⟨Y,(show Y.IsPrime from Ideal.isPrime_of_prime hy),hy.ne_zero⟩
  haveI : Y.IsPrime := Ideal.isPrime_of_prime hy
  have he : idealOf v.val = Y.comap a := by
    apply Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.comap _).ne_top
    exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_factors hY'))
  have hx : Reduction.below L y = v.val := Subtype.ext he.symm
  have hp : Primes.below y = p := by
    rw [← RationalSet.same L y,hx,GoodPencil.at_coefficient]
  refine ⟨⟨y,(not_iff_not.mp Primes.below_ne).mp hp⟩,Finset.mem_filter.mpr ?_,rfl⟩
  exact ⟨Finset.mem_univ _,Subtype.ext hx⟩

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
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

variable [Algebra L K]

theorem mass_over [Fintype (atPrime K p)] (v : atPrime L p) :
    ∑ y ∈ Finset.univ.filter (fun y : atPrime K p ↦ downPrime L y = v), primeDegree K p y =
      primeDegree L p v * finrank L K := by
  rw [← fibre_sum v,Finset.mul_sum]
  apply Finset.sum_congr rfl
  exact fun y hy ↦ absolute_degree (congrArg Subtype.val (Finset.mem_filter.mp hy).2)

theorem EqualMass.along (K : Type u) [Field K] [NumberField K] [Algebra L K]
    (h : EqualMass m (primeDegree L p)) : EqualMass m (primeDegree K p) := by
  obtain ⟨_,f,c,hc⟩ := h
  letI := (atPrime_finite K p).fintype
  refine ⟨inferInstance,f ∘ downPrime L,c * finrank L K,fun j ↦ ?_⟩
  rw [← Finset.sum_fiberwise _ (downPrime L),← hc,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h : ∀ y ∈ Finset.univ.filter (fun y : atPrime K p ↦ downPrime L y = v),
      (f ∘ downPrime L) y = f v := fun y hy ↦ congrArg f (Finset.mem_filter.mp hy).2
  by_cases hv : f v = j
  · rw [if_pos hv,← mass_over]
    exact Finset.sum_congr rfl fun y hy ↦ if_pos ((h _ hy).trans hv)
  rw [if_neg hv,zero_mul]
  exact Finset.sum_eq_zero fun y hy ↦ if_neg ((h _ hy).symm ▸ hv)

theorem EqualMass.divides {f : T → ℕ} (h : EqualMass m f) : m ∣ ∑ t, f t := by
  obtain ⟨a,c,hc⟩ := h.split
  rw [← Finset.sum_fiberwise _ a,Finset.sum_congr rfl
    (fun i _ ↦ (Finset.sum_filter _ _).trans (hc i)),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact dvd_mul_right m c



end AfterPotential
end BUFM.PositiveBG
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Choosing the local charts from arithmetic hypotheses -/
noncomputable section
namespace BUFM.PositiveBG.AfterPotential
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 

def Balanced (ι ω : Type u) [Fintype ι] [Fintype ω] (w : T → ℕ) : Prop :=
  ∃ m : ℕ, required ι ω ≤ m ∧ EqualMass m w ∧
    m * threshold (Fintype.card (Rows ι ω)) (Fintype.card T) ≤ ∑ i, w i

structure BalancedSpace (ρ : GK K →* Point d ν) (X : FullSpace U p b (Rows ι ω) O)
    (χ : Z →* Oˣ) (f : ResidueField D →+* ResidueField O) : Prop where
  position : Positioned X
  bound : CyclotomicWitness ρ p b
  odd : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1
  dyadic : p = 2 → ∀ z, χ z = 1
  real : χ (ρ (arch U)).tag = 1
  scalars : ∀ z, f (ν z).val = residue O (χ z).val
  large : 2 * Fintype.card (Rows ι ω) + 1 < Nat.card (ResidueField O)
  degrees : (∑ i, X.deg i) = Fintype.card U.real.W
  copies : Balanced ι ω X.deg

theorem BalancedSpace.prepared (R : BalancedSpace ρ X χ f) (H : ResidualLattice U p ρ) :
    BeforeFlags ρ X (Pairing.entire d) χ f := by
  refine ⟨H.point,H.onto,Pairing.into_entire d,fun _ _ ↦ trivial,R.bound,R.odd,?_,R.dyadic,
    R.real,R.scalars,R.large,R.degrees⟩
  intro h
  obtain ⟨o⟩ := H.middle.mpr h
  rw [H.swap]
  exact ⟨mid o,rfl⟩

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] in
theorem BalancedSpace.at_p (R : BalancedSpace ρ X χ f) : Nonempty X.t := by
  classical
  by_contra hh
  have hz (i : T) : X.deg i = 0 := by
    rcases X.cover i with ht|hs
    · exact (hh ⟨⟨i,ht⟩⟩).elim
    exact X.atOld ⟨i,hs⟩
  have he := R.degrees
  haveI : Nonempty U.real.W := ⟨U.real.arch⟩
  simp [hz,ne_of_lt (Fintype.card_pos (α := U.real.W))] at he

end BUFM.PositiveBG.AfterPotential


/-! # The two chart families on the given CM field -/
noncomputable section
namespace BUFM.PositiveBG.AfterPotential
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 


variable [Subsingleton ω] [Nonempty ι] [Finite (ResidueField O)]

theorem BalancedSpace.choose (R : BalancedSpace ρ X χ f) (H : ResidualLattice U p ρ) :
    ∃ (gap : ℕ) (G : T → Chart (Rows ι ω) (ResidueField O)),
      BeforeMarking ρ (withOrders X (fun i ↦ (G i).idx)) (Pairing.entire d) χ f G gap ∧
      Nonempty (TwoFlags d (withOrders X (fun i ↦ (G i).idx)) χ PairedModel.flip G gap) := by
  classical
  obtain ⟨m,hm,h,hb⟩ := R.copies
  obtain ⟨t,gap,h₁,h₂,h₃⟩ := h.allocate hm hb
  obtain ⟨κ,β,ht,hb⟩ := H.labels
  exact ⟨gap,paired_flags orderOfNonempty β t (R.prepared H) hb (H.ordered R.dyadic)
    ht h₁ h₂ h₃ H.swap⟩

end BUFM.PositiveBG.AfterPotential

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The ratio of the global degree to the number of marked places is enough -/
noncomputable section
namespace BUFM.PositiveBG.AfterPotential
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] {n k : ℕ}


structure Partition (X : FullSpace U p b (Rows ι ω) O) : Prop where
  total : (∑ i : X.t, (X.ord i).D) = Fintype.card U.real.W
  lists : ∃ m : ℕ, required ι ω ≤ m ∧ EqualMass m (fun i : X.t ↦ (X.ord i).D) ∧
    m * (degreeRatio (Fintype.card (Rows ι ω)) * Fintype.card T) ≤ Fintype.card U.real.W

theorem Partition.degrees (h : Partition X) :
    (∑ i, X.deg i) = Fintype.card U.real.W := X.degree_sum.trans h.total

theorem Partition.repeated (h : Partition X) : Balanced ι ω X.deg := by
  haveI : Nonempty U.real.W := ⟨U.real.arch⟩
  have hs : 0 < Fintype.card T := by
    by_contra! hn
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    have hp : 0 < ∑ i, X.deg i := h.degrees.symm ▸ Fintype.card_pos
    simp at hp
  obtain ⟨m,hm,he,hd⟩ := h.lists
  refine ⟨m,hm,?_,?_⟩
  · obtain ⟨f,c,hc⟩ := he.split
    haveI : NeZero m := by
      cases m with
      | zero => simp [required] at hm
      | succ n => infer_instance
    let g : T → Fin m := Sum.elim f (fun _ ↦ 0) ∘ (joinSites X).symm
    refine ⟨inferInstance,g,c,fun j ↦ ?_⟩
    rw [← Equiv.sum_comp (joinSites X),Fintype.sum_sum_type]
    simpa only [g,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,joinSites_p,
      joinSites_old,ite_self,Finset.sum_const_zero,add_zero] using hc j
  rw [h.degrees]
  exact (Nat.mul_le_mul_left _ (ratio_dominates _ hs)).trans hd

end BUFM.PositiveBG.AfterPotential

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Realizing the degree hypotheses for the final space -/
noncomputable section
namespace BUFM.PositiveBG.AfterPotential
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel 
open scoped Classical
variable {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (a : LocalParameters U p b h (Rows ι ω) R) (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})

theorem degrees {m : ℕ} (B : Finset ℕ) (d : T → ℕ)
    (hp : p ∈ B) (hf : ∀ i, rationalBelow U i ∈ B)
    (he : ∀ y ∈ B, ∑ i ∈ Finset.univ.filter (fun j ↦ rationalBelow U j = y), d i =
        Fintype.card U.real.W)
    (hd : ∀ i, B.card * (m * degreeRatio (Fintype.card (Rows ι ω))) ≤ d i)
    (ha : ∀ i, (a.prime i).A.D = d i)
    (hm : required ι ω ≤ m)
    (hL : EqualMass m (fun i : overPrime U p ↦ d i)) :
    Partition (BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.space a E) := by
  constructor
  · change (∑ i : overPrime U p, (a.prime i).A.D) = _
    simp_rw [ha]
    rw [sum_along_prime]
    exact he p hp
  refine ⟨m,hm,?_,?_⟩
  · change EqualMass m (fun i : overPrime U p ↦ (a.prime i).A.D)
    simp_rw [ha]
    exact hL
  rw [← mul_assoc]
  exact size_from_degrees B _ d _ _ (Finset.card_pos.mpr ⟨p,hp⟩) hf he hd

end BUFM.PositiveBG.AfterPotential


/-! # Identifying the repeated lists independently of the chosen catalogue -/
noncomputable section
namespace BUFM.PositiveBG.AfterPotential
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open SectionTen Flags PairedModel RationalSet
open scoped Classical
variable {d : Set ℕ} {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    (X : Catalogue (atField K d) T)

theorem catalogue_copies (hp : p ∈ d) {m : ℕ} (a : EqualMass m (primeDegree K p)) :
    EqualMass m (fun i : overPrime X p ↦ Sites.degree (X.primes i).val) := by
  obtain ⟨ft,f,c,hc⟩ := a
  exact EqualMass.transfer (m:=m) (d:=primeDegree K p) ⟨ft,f,c,hc⟩ (indicesAtP X hp) (fun _ ↦ rfl)
end BUFM.PositiveBG.AfterPotential



