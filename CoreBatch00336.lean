import BUFM.OldInputs
import Mathlib.RingTheory.Localization.Ideal
import BUFM.HenselBasis
import BUFM.PowerPolynomial
import CoreBatch00334


-- Positive.BranchesOnPrincipalOpen
section



/-! # Generic points on the open where Frobenius is invertible -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


abbrev localize (x : R) := algebraMap R (Localization.Away x)

theorem open_contraction (hp : P.IsPrime) (h : x ∉ P) :
    (P.map (localize x)).comap (localize x) = P :=
  IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers x) _ P hp
    ((Ideal.disjoint_powers_iff_not_mem x hp.isRadical).mpr h)

theorem open_generic (hp : P ∈ I.minimalPrimes) (h : x ∉ P) :
    P.map (localize x) ∈ (I.map (localize x)).minimalPrimes := by
  have h₁ := (Ideal.disjoint_powers_iff_not_mem x hp.1.1.isRadical).mpr h
  refine ⟨⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x)
    _ P hp.1.1 h₁,Ideal.map_mono hp.1.2⟩,?_⟩
  intro Z hz hz'
  have h₂ : Z.comap (localize x) ≤ P := by
    simpa only [open_contraction hp.1.1 h] using Ideal.comap_mono (f := localize x) hz'
  haveI := hz.1
  have h₃ := hp.2 ⟨Ideal.IsPrime.comap (localize x),Ideal.map_le_iff_le_comap.mp hz.2⟩ h₂
  exact Ideal.map_le_iff_le_comap.mpr h₃

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.OpenComponentSpecialization
section


/-! # Irreducible specializations on a principal open separate the branches at every point there -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


/-- Each reduced horizontal component has irreducible special fibre.
The radical is formed after adding the uniformizer to one minimal prime. -/
def ComponentFibres (I : Ideal R) (π : R) : Prop :=
  ∀ P ∈ I.minimalPrimes, (P ⊔ Ideal.span {π}).radical.IsPrime

theorem only_generic (hp : P ∈ I.minimalPrimes)
    (e : ComponentFibres (I.map (localize x)) (localize x π))
    (hq : Q ∈ (I ⊔ Ideal.span {π}).minimalPrimes) (hx : x ∉ Q) (le : P ≤ Q) :
    Q = ((P.map (localize x) ⊔ Ideal.span {localize x π}).radical).comap (localize x) := by
  let f := localize x
  let J := P ⊔ Ideal.span {π}
  have hJ : J.map f = P.map f ⊔ Ideal.span {f π} := by
    unfold J
    rw [Ideal.map_sup, Ideal.map_span,Set.image_singleton]
  have hn : (J.map f).radical.IsPrime := by
    rw [hJ]
    exact e _ (open_generic hp (fun he ↦ hx (le he)))
  have L : J ≤ Q := sup_le le (le_sup_right.trans hq.1.2)
  have hr := Ideal.radical_mono (Ideal.map_mono (f := f) L)
  rw [(open_generic hq hx).1.1.radical] at hr
  have hle : ((J.map f).radical).comap f ≤ Q :=
    (Ideal.comap_mono hr).trans (open_contraction hq.1.1 hx).le
  have hge : I ⊔ Ideal.span {π} ≤ ((J.map f).radical).comap f :=
    (sup_le_sup_right hp.1.2 _).trans (Ideal.map_le_iff_le_comap.mp Ideal.le_radical)
  rw [← hJ]
  exact le_antisymm (hq.2 ⟨Ideal.IsPrime.comap f,hge⟩ hle) hle

theorem separation {m : Ideal R} (h : x ∉ m)
    (e : ComponentFibres (I.map (localize x)) (localize x π)) :
    SeparatesAt I (I ⊔ Ideal.span {π}) m := by
  intro P hp Q hq pq qm Z hz pz zm
  exact (only_generic hp e hq (mt (@qm _) h) pq).trans
    (only_generic hp e hz (mt (@zm _) h) pz).symm

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.IdentityFrobeniusOpen
section


/-! # The identity pair belongs to the Frobenius principal open -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


abbrev determinant (ι A : Type u) [CommRing A] [Fintype ι] [DecidableEq ι] :=
  (1 + mat (MvPolynomial.X : Cells ι → Polys ι A) false).det

theorem det_not_mem [IsLocalRing A] (ha : Irreducible a) :
    determinant ι A ∉ center (Cells ι) a := by
  let f : Polys ι A →+* ResidueField A := (residue A).comp MvPolynomial.constantCoeff
  have hX (i : Cells ι) : f (MvPolynomial.X i) = 0 := by simp [f]
  have hc : center (Cells ι) a ≤ RingHom.ker f := by
    refine sup_le (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact RingHom.mem_ker.mpr (hX _)
    · rw [RingHom.mem_ker,scalar]
      change residue A (MvPolynomial.constantCoeff (MvPolynomial.C a)) = 0
      rw [MvPolynomial.constantCoeff_C,residue_eq_zero_iff]
      exact ha.not_isUnit
  have hm : f.mapMatrix (mat MvPolynomial.X false) = 0 := by
    ext i j
    exact hX _
  intro he
  have z := RingHom.mem_ker.mp (hc he)
  rw [determinant,RingHom.map_det,map_add,map_one,hm,add_zero,det_one] at z
  exact one_ne_zero z

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.PowersOfTameGenerator
section




/-! # The closed equations for every power of a tame inertia generator -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


variable (M N : Matrix ι ι R)
open Polynomial

abbrev powers (q : ℕ) (N : Matrix ι ι R) (y : Cells ι → R) : Ideal R :=
  let Φ := 1 + mat y false
  let W := 1 + mat y true
  Ideal.span {a | (∃ m n : ℕ, a = ((W^m).charpoly - (N^m).charpoly).coeff n) ∨
    (∃ i j, a = (Φ * W - W^q * Φ) i j)}

theorem pow_relations (f : R →+* S)
    (h : (f.mapMatrix M).charpoly = (f.mapMatrix N).charpoly) (m n : ℕ) :
    f (((M^m).charpoly - (N^m).charpoly).coeff n) = 0 := by
  have he := power_charpoly h m
  rw [← map_pow,← map_pow,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    Matrix.charpoly_map,Matrix.charpoly_map] at he
  rw [← Polynomial.coeff_map,Polynomial.map_sub,he,sub_self,coeff_zero]

theorem powers_eq (q : ℕ) (y : Cells ι → R) :
    powers q N y = typeEquations q N.charpoly y := by
  let T := typeEquations q N.charpoly y
  let f := Ideal.Quotient.mk T
  let W := 1 + mat y true
  have eq : (f.mapMatrix W).charpoly = (f.mapMatrix N).charpoly := by
    rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,Matrix.charpoly_map,Matrix.charpoly_map]
    apply Polynomial.ext
    intro n
    rw [coeff_map,coeff_map,← sub_eq_zero,← map_sub,← coeff_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨n,rfl⟩))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (⟨m,n,rfl⟩|h)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (pow_relations W N f eq m n)
    · exact Ideal.subset_span (Or.inr h)
  · apply Ideal.span_le.mpr
    rintro _ (⟨n,rfl⟩|h)
    · exact Ideal.subset_span (Or.inl ⟨1,n,by rw [pow_one,pow_one]⟩)
    · exact Ideal.subset_span (Or.inr h)

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.MinimalAfterQuotient
section


/-! # Passing from the lifting ring to its formal matrix presentation -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


theorem contract (h : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change P ⊔ RingHom.ker (Ideal.Quotient.mk I) = P
  rw [Ideal.mk_ker,sup_eq_left.mpr h]

theorem min_on_quotient (h : I ≤ J) (hp : P ∈ J.minimalPrimes) :
    P.map (Ideal.Quotient.mk I) ∈ (J.map (Ideal.Quotient.mk I)).minimalPrimes := by
  haveI := hp.1.1
  have hi := h.trans hp.1.2
  have hj : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rw [Ideal.mk_ker]; exact hi
  refine ⟨⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hj,
    Ideal.map_mono hp.1.2⟩,?_⟩
  intro U hu he
  haveI := hu.1
  have hc := (Ideal.comap_mono he).trans (contract hi).le
  exact Ideal.map_le_iff_le_comap.mpr
    (hp.2 ⟨Ideal.IsPrime.comap _,Ideal.map_le_iff_le_comap.mp hu.2⟩ hc)

theorem whole_min (hp : P ∈ I.minimalPrimes) :
    P.map (Ideal.Quotient.mk I) ∈ minimalPrimes (R ⧸ I) := by
  have h := min_on_quotient le_rfl hp
  rw [(Ideal.map_eq_bot_iff_le_ker _).mpr (Ideal.mk_ker (I := I)).ge] at h
  exact h

theorem fibre_min (h : Q ∈ (I ⊔ Ideal.span {π}).minimalPrimes) :
    Q.map (Ideal.Quotient.mk I) ∈ (Ideal.span {Ideal.Quotient.mk I π}).minimalPrimes := by
  have hr := min_on_quotient (le_sup_left (a := I)) h
  rwa [Ideal.map_sup,(Ideal.map_eq_bot_iff_le_ker _).mpr (Ideal.mk_ker (I := I)).ge,
    bot_sup_eq,Ideal.map_span,Set.image_singleton] at hr

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.GenericLiftsInPresentation
section


/-! # Pullback of horizontal generic points and specialization from the completed lifting ring -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


def Whole (R : Type u) [CommRing R] (π : R) (d : ℕ) : Prop :=
  ∀ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = d+1 ∧ π ∉ P

def UniqueLift (R : Type u) [CommRing R] (π : R) : Prop :=
  ∀ Q ∈ (Ideal.span {π}).minimalPrimes, ∃! P, P ∈ minimalPrimes R ∧ P ≤ Q

def IrreducibleSpectrum (R : Type u) [CommRing R] : Prop :=
  ∃! P, P ∈ minimalPrimes R

theorem whole (u : Whole (R ⧸ I) (Ideal.Quotient.mk I π) d) : Horizontal I π d := by
  constructor
  · intro P hp
    have he := (u _ (whole_min hp)).1
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hp.1.2)] at he
    simpa using he
  · intro P hp hn
    exact (u _ (whole_min hp)).2 (Ideal.mem_map_of_mem _ hn)

theorem from_quotient {W : Ideal (R ⧸ I)} (h : W ∈ minimalPrimes (R ⧸ I)) :
    Ideal.comap (Ideal.Quotient.mk I) W ∈ I.minimalPrimes := by
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨W,h,rfl⟩

theorem lifts (u : UniqueLift (R ⧸ I) (Ideal.Quotient.mk I π)) :
    Lifts I (I ⊔ Ideal.span {π}) := by
  intro Q hq
  obtain ⟨P,⟨hp,hp'⟩,e⟩ := u _ (fibre_min hq)
  refine ⟨P.comap (Ideal.Quotient.mk I),
    ⟨from_quotient hp,(Ideal.comap_mono hp').trans (contract (le_sup_left.trans hq.1.2)).le⟩,?_⟩
  rintro T ⟨ht,ht'⟩
  rw [← e _ ⟨whole_min ht,Ideal.map_mono ht'⟩,contract ht.1.2]

theorem single (u : IrreducibleSpectrum (R ⧸ I)) : ∃! P, P ∈ I.minimalPrimes := by
  obtain ⟨W,hW,e⟩ := u
  refine ⟨W.comap (Ideal.Quotient.mk I),from_quotient hW,?_⟩
  intro P hp
  rw [← e _ (whole_min hp),contract hp.1.2]

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.MatrixLiftingPresentation
section


/-! # The completed matrix presentation with all inertia conditions -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


open Polynomial

abbrev allEquations (q : ℕ) (α : ι → A) : Ideal (AmbientRing ι A) :=
  powers q (diagonal (base ι A ∘ α)) MvPowerSeries.X

theorem all_distinct (q : ℕ) (α : ι → A) : allEquations q α = splitType q α := by
  rw [allEquations,powers_eq,LocalBasis.diagonal_poly]
  rfl

theorem all_trivial (q : ℕ) :
    allEquations q (fun _ : ι ↦ (1 : A)) = unitType ι A q := by
  rw [all_distinct,splitType,unitType]
  simp only [typePolynomial,Function.comp_apply,map_one,Finset.prod_const,Finset.card_univ]

structure CaseOne (I : Ideal R) (π : R) (d : ℕ) : Prop where
  horizontal : Whole (R ⧸ I) (Ideal.Quotient.mk I π) d
  unique : UniqueLift (R ⧸ I) (Ideal.Quotient.mk I π)

structure CaseTwo (I : Ideal R) (π : R) (d : ℕ) : Prop where
  horizontal : Whole (R ⧸ I) (Ideal.Quotient.mk I π) d
  irreducible : IrreducibleSpectrum (R ⧸ I)

def Algebraic (ι : Type u) [Fintype ι] [DecidableEq ι] (a : A) (q : ℕ) : Prop :=
  let f := localize (determinant ι A)
  ComponentFibres ((alg ι A q).map f) (f (scalar (Cells ι) a))

/-- The two assertions of Thorne, Proposition 3.16, for completed local
lifting rings. The condition on inertia is imposed on all nonnegative
powers of the fixed generator. The separation of special generic points
will be proved directly from the tame equations. -/
def Thorne (p : ℕ) : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a : A} {q : ℕ}, Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] →
      CaseOne (allEquations q (fun _ : ι ↦ (1 : A))) (base ι A a) (Fintype.card ι ^ 2) ∧
      ∀ α : ι → A, Function.Injective α → (∀ i, residue A (α i) = 1) →
        (∀ i, α i ^ (q-1) = 1) →
        CaseTwo (allEquations q α) (base ι A a) (Fintype.card ι ^ 2)

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.PointsOfTheUnipotentInertiaSchemeInMatrixCoordinates
section



/-! # The matrix functor with invertible Frobenius and unipotent inertia -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 270000
variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℕ} {a : A}
    {c : A →+* B} {X Y : Matrix ι ι B}

namespace PairScheme


def Pair (q : ℕ) (X Y : Matrix ι ι R) : Prop :=
  IsUnit X.det ∧ Y.charpoly = (Polynomial.X-1)^Fintype.card ι ∧ X * Y = Y^q * X

def Universal (q : ℕ) (c : A →+* B) (X Y : Matrix ι ι B) : Prop :=
  Pair q X Y ∧ ∀ (R : Type u) [CommRing R] (l : A →+* R) (U V : Matrix ι ι R), Pair q U V →
    ∃! f : B →+* R, f.comp c = l ∧ f.mapMatrix X = U ∧ f.mapMatrix Y = V

abbrev variableMatrix (ι A : Type u) [CommRing A] [Fintype ι] [DecidableEq ι] (b : Bool) :
    Matrix ι ι (Polys ι A) :=
  1 + mat MvPolynomial.X b

theorem equations (f : Polys ι A →+* B) :
    Pair q (f.mapMatrix (variableMatrix ι A false)) (f.mapMatrix (variableMatrix ι A true)) ↔
    IsUnit (f (determinant ι A)) ∧ alg ι A q ≤ RingHom.ker f := by
  rw [Pair,determinant,RingHom.map_det,alg,specialType,type_equations,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]
  have hm (b) : f.mapMatrix (variableMatrix ι A b) = 1 + mat (f ∘ MvPolynomial.X) b := by
    rw [variableMatrix,map_add,map_one]; rfl
  rw [hm,hm]
  rfl

theorem functorial (h : Pair q X Y) (f : B →+* R) : Pair q (f.mapMatrix X) (f.mapMatrix Y) := by
  obtain ⟨hx,hy,he⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [← RingHom.map_det]; exact hx.map f
  · rw [RingHom.mapMatrix_apply,Matrix.charpoly_map,hy,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]
  · rw [← map_mul,he,map_mul,map_pow]

end PairScheme
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheShiftedCoordinatesOfTheTwoUniversalMatrices
section


/-! # Universal polynomial coordinates centered at two identity matrices -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 270000
variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℕ} {a : A}
    {c : A →+* B} {X Y : Matrix ι ι B}

namespace PairScheme

def coords (U V : Matrix ι ι R) : Cells ι → R :=
  fun i ↦ ((if i.1 then V else U) - 1) i.2.1 i.2.2

theorem images (l : A →+* R) (U V : Matrix ι ι R) (b : Bool) :
    (MvPolynomial.eval₂Hom l (coords U V)).mapMatrix (variableMatrix ι A b) =
      if b then V else U := by
  rw [variableMatrix,map_add,map_one]
  have he : (MvPolynomial.eval₂Hom l (coords U V)).mapMatrix (mat MvPolynomial.X b) =
      (if b then V else U) - 1 := by
    ext i j
    exact MvPolynomial.eval₂Hom_X' l (coords U V) (b,i,j)
  rw [he,add_comm,sub_add_cancel]

theorem unique_on_variables {f g : Polys ι A →+* R} (hc : f.comp MvPolynomial.C = g.comp MvPolynomial.C)
    (hm : ∀ b, f.mapMatrix (variableMatrix ι A b) = g.mapMatrix (variableMatrix ι A b)) :
    f = g := by
  apply MvPolynomial.ringHom_ext (fun x ↦ DFunLike.congr_fun hc x)
  rintro ⟨b,i,j⟩
  have e := hm b
  rw [variableMatrix,map_add,map_one,map_add,map_one,add_right_inj] at e
  exact congrArg (fun M : Matrix ι ι R ↦ M i j) e

theorem polynomial (l : A →+* R) (U V : Matrix ι ι R) :
    ∃! f : Polys ι A →+* R, f.comp MvPolynomial.C = l ∧
    f.mapMatrix (variableMatrix ι A false) = U ∧ f.mapMatrix (variableMatrix ι A true) = V := by
  let f := MvPolynomial.eval₂Hom l (coords U V)
  have h : f.comp MvPolynomial.C = l := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have hu : f.mapMatrix (variableMatrix ι A false) = U := images l U V false
  have hv : f.mapMatrix (variableMatrix ι A true) = V := images l U V true
  refine ⟨f,⟨h,hu,hv⟩,?_⟩
  rintro g ⟨hc,hU,hV⟩
  exact unique_on_variables (hc.trans h.symm)
    (fun b ↦ by cases b; exact hU.trans hu.symm; exact hV.trans hv.symm)

end PairScheme
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.FactorizationThroughAPrincipalOpenWithEquations
section


/-! # The universal map through the equations on a principal open -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 270000
variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℕ} {a : A}
    {c : A →+* B} {X Y : Matrix ι ι B}

namespace PairScheme

abbrev openRing (I : Ideal A) (z : A) :=
  (Localization.Away z) ⧸ (I.map (localize z))

abbrev baseMap (I : Ideal A) (z : A) : A →+* openRing I z :=
  (Ideal.Quotient.mk _).comp (localize z)

theorem base_properties (I : Ideal A) (z : A) :
    IsUnit (baseMap I z z) ∧ I ≤ RingHom.ker (baseMap I z) := by
  constructor
  · exact (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away z) z).map
      (Ideal.Quotient.mk _)
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)

theorem base_lift {I : Ideal A} {z : A} (f : A →+* R) (hu : IsUnit (f z))
    (hi : I ≤ RingHom.ker f) :
    ∃! g : openRing I z →+* R, g.comp (baseMap I z) = f := by
  let t : Localization.Away z →+* R := IsLocalization.Away.lift z hu
  have he : t.comp (localize z) = f := RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  have hi' : I.map (localize z) ≤ RingHom.ker t := by
    rwa [Ideal.map_le_iff_le_comap,RingHom.comap_ker,he]
  let g : openRing I z →+* R := Ideal.Quotient.lift _ t (fun _ hx ↦ hi' hx)
  have hf : g.comp (baseMap I z) = f := he
  refine ⟨g,hf,fun k hk ↦ ?_⟩
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact hk.trans hf.symm

end PairScheme
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheAlgebraRepresentingTheUnipotentInertiaMatrixPairs
section


/-! # The representing algebra of pairs with unipotent inertia -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 270000
variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ℕ} {a : A}
    {c : A →+* B} {X Y : Matrix ι ι B}

namespace PairScheme

theorem base_unique {I : Ideal A} {z : A} {g k : openRing I z →+* R}
    (h : g.comp (baseMap I z) = k.comp (baseMap I z)) : g = k := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact h

theorem universal (q : ℕ) (ι A : Type u) [Fintype ι] [DecidableEq ι] [CommRing A] :
    let j := baseMap (alg ι A q) (determinant ι A)
    Universal q (j.comp MvPolynomial.C) (j.mapMatrix (variableMatrix ι A false))
      (j.mapMatrix (variableMatrix ι A true)) := by
  intro j
  refine ⟨(equations j).mpr (base_properties _ _),?_⟩
  intro R _ l U V h
  obtain ⟨f,⟨hc,hU,hV⟩,hf⟩ := polynomial l U V
  have h' : Pair q (f.mapMatrix (variableMatrix ι A false))
      (f.mapMatrix (variableMatrix ι A true)) := by rwa [hU,hV]
  obtain ⟨hu,hi⟩ := (equations f).mp h'
  obtain ⟨g,hg,_⟩ := base_lift f hu hi
  change g.comp j = f at hg
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · rw [← RingHom.comp_assoc,hg,hc]
  · change (g.comp j).mapMatrix _ = _
    rw [hg,hU]
  · change (g.comp j).mapMatrix _ = _
    rw [hg,hV]
  · rintro k ⟨hk,hk₁,hk₂⟩
    exact base_unique ((hf (k.comp j) ⟨hk,hk₁,hk₂⟩).trans hg.symm)

end PairScheme
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.AffineProductMaps
section


/-! # Functorial finite changes of the affine base -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Product
variable (P : Product l s)
    {u : R →+* T} {a : S →+* T}

def pair (h : a.comp s = u.comp l) := Classical.choose (P.lift u a h)

theorem left (h : a.comp s = u.comp l) : (P.pair h).comp P.j = u :=
  (Classical.choose_spec (P.lift u a h)).1

theorem right (h : a.comp s = u.comp l) : (P.pair h).comp P.b = a :=
  (Classical.choose_spec (P.lift u a h)).2

theorem factors (h : a.comp s = u.comp l) (f : P.D →+* T)
    (hu : f.comp P.j = u) (ha : f.comp P.b = a) : f = P.pair h :=
  P.unique f _ (hu.trans (P.left h).symm) (ha.trans (P.right h).symm)

theorem natural (h : a.comp s = u.comp l) (f : T →+* Λ)
    (hc : (f.comp a).comp s = (f.comp u).comp l) : f.comp (P.pair h) = P.pair hc :=
  P.factors hc _ (congrArg f.comp (P.left h)) (congrArg f.comp (P.right h))

theorem base_change (Q : Product l s') {v : S →+* A} (h : v.comp s = s') :
    ∃ k : P.D →+* Q.D, k.Finite ∧ k.comp P.j = Q.j ∧ k.comp P.b = Q.b.comp v := by
  obtain ⟨k,hk,hv⟩ := P.lift Q.j (Q.b.comp v) (by rw [RingHom.comp_assoc,h,Q.triangle])
  exact ⟨k,RingHom.Finite.of_comp_finite (hk.symm ▸ Q.finite : (k.comp P.j).Finite),hk,hv⟩

def projection {Y : Type u} [TopologicalSpace Y] (p : Projection P.D Y) : Projection R Y :=
  ⟨PrimeSpectrum.comap P.j ∘ p.p,(PrimeSpectrum.comap P.j).continuous.comp p.cont,
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ P.finite.to_isIntegral).comp p.closed⟩

end Product

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.OrdinaryFlagVariety
section


/-! # Functors of points of the ordinary full flag variety over one base -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

/-- The ordinary flag variety over one affine scheme. A tuple of frames
over a test ring gives a continuous map on spectra. The map is natural
under pullback to a field. -/
structure Variety (o : J → Index ι) (B : Type u) [CommRing B] where
  Y : Type u
  [top : TopologicalSpace Y]
  [finite : NoetherianSpace Y]
  [t0 : T0Space Y]
  [sober : QuasiSober Y]
  P : Projection B Y
  family : ∀ {T : Type u} [CommRing T], (B →+* T) → Frames J ι T → C(PrimeSpectrum T,Y)
  over : ∀ {T : Type u} [CommRing T] (d : B →+* T) (U : Frames J ι T) (z : PrimeSpectrum T),
      P.p (family d U z) = PrimeSpectrum.comap d z
  natural : ∀ {T E : Type u} [CommRing T] [Field E]
      (d : B →+* T) (U : Frames J ι T) (f : T →+* E),
      family d U (kernelPoint f) =
        family (f.comp d) (change f U) (kernelPoint (RingHom.id E))
  basis : ∀ {E : Type u} [Field E] (d : B →+* E) (U V : Frames J ι E),
      transition o U V → family d U = family d V

attribute [instance] Variety.top Variety.finite Variety.t0 Variety.sober

namespace Variety
variable {V : Variety o B}

/-- An affine open trivializing the tautological flags. Its inclusion is
a monomorphism. A morphism from a local scheme factors through the open
if it sends the closed point into it. -/
structure Chart (V : Variety o B) where
  D : Type u
  [ring : CommRing D]
  [noetherian : IsNoetherianRing D]
  j : B →+* D
  ft : j.FiniteType
  U : Frames J ι D
  emb : IsOpenEmbedding (V.family j U)
  mono : ∀ {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    (f g : D →+* Λ), f.comp j = g.comp j →
    transition o (change f U) (change g U) → f = g
  localPoint : ∀ {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    (d : B →+* Λ) (W : Frames J ι Λ),
    V.family d W (kernelPoint (residue Λ)) ∈ Set.range (V.family j U) →
      ∃ f : D →+* Λ, f.comp j = d ∧ transition o (change f U) W

attribute [instance] Chart.ring Chart.noetherian

def Covered (V : Variety o B) : Prop :=
  ∀ y : V.Y, ∃ H : Chart V, y ∈ Set.range (V.family H.j H.U)

def pt (V : Variety o B) (d : B →+* E) (U : Frames J ι E) : V.Y :=
  V.family d U (kernelPoint (RingHom.id E))

theorem extend {E' : Type u} [Field E'] (V : Variety o B)
    (d : B →+* E) (U : Frames J ι E) (f : E →+* E') :
    V.pt (f.comp d) (change f U) = V.pt d U := by
  have he : kernelPoint f = kernelPoint (RingHom.id E) :=
    PrimeSpectrum.ext (RingHom.ker_comp_of_injective (RingHom.id E) f.injective)
  exact (V.natural d U f).symm.trans (congrArg (V.family d U) he)

theorem point_congr (V : Variety o B) {a b : B →+* E} {U V' : Frames J ι E}
    (he : a = b) (ht : transition o U V') : V.pt a U = V.pt b V' := by
  subst b
  exact DFunLike.congr_fun (V.basis a U V' ht) _

theorem over_pt (V : Variety o B) (d : B →+* E) (U : Frames J ι E) :
    V.P.atPoint (V.pt d U) = RingHom.ker d := by
  rw [pt,Projection.atPoint,V.over]
  exact RingHom.comap_ker (RingHom.id E) d

end Variety

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.AffineFlagLifts
section


/-! # Factoring field points and lifting through a trivializing open -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Variety
variable {V : Variety o B} {W : Variety o A}

theorem specialize (V : Variety o B) [IsDomain T] {E' : Type u} [Field E']
    (d : B →+* T) (U : Frames J ι T) (f : T →+* E) (g : T →+* E')
    (hf : Function.Injective f) :
    V.pt (f.comp d) (change f U) ⤳ V.pt (g.comp d) (change g U) := by
  rw [pt,pt,← V.natural,← V.natural]
  apply Specializes.map _ (V.family d U).continuous
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  intro x hx
  have hx' : x = 0 := hf ((show f x = 0 from hx).trans (map_zero f).symm)
  subst x
  exact Ideal.zero_mem _

theorem Chart.through (H : Chart V) (d : B →+* E) (U : Frames J ι E)
    (q : PrimeSpectrum H.D) (he : V.pt d U = V.family H.j H.U q) :
    ∃ f : H.D →+* E, kernelPoint f = q ∧ f.comp H.j = d ∧ transition o (change f H.U) U := by
  have hz : kernelPoint (residue E) = kernelPoint (RingHom.id E) :=
    PrimeSpectrum.ext (RingHom.ker_comp_of_injective (RingHom.id E) (residue E).injective)
  obtain ⟨f,hf,ht⟩ := H.localPoint d U (by rw [hz];exact ⟨q,he.symm⟩)
  exact ⟨f,H.emb.injective ((V.natural H.j H.U f).trans ((V.point_congr hf ht).trans he)),hf,ht⟩

theorem Chart.lift (H : Chart V) [IsLocalRing Λ] [IsNoetherianRing Λ]
    (d : B →+* Λ) (U : Frames J ι Λ) (g : H.D →+* ResidueField Λ)
    (hg : g.comp H.j = (residue Λ).comp d)
    (ht : transition o (change g H.U) (change (residue Λ) U)) :
    ∃ f : H.D →+* Λ, f.comp H.j = d ∧ (residue Λ).comp f = g ∧
      transition o (change f H.U) U := by
  obtain ⟨f,hf,hU⟩ := H.localPoint d U
    ⟨kernelPoint g,(V.natural _ _ _).trans ((V.point_congr hg ht).trans (V.natural d U _).symm)⟩
  refine ⟨f,hf,H.mono _ _ ?_ ((hU.map (residue Λ)).trans ht.symm),hU⟩
  rw [RingHom.comp_assoc,hf,hg]

end Variety

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.TransportFlagPoints
section


/-! # Independence of the representative under restriction of scalars -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Variety
variable {V : Variety o B} {W : Variety o A}

theorem Covered.representative (h : W.Covered) (y : W.Y) :
    ∃ (E : Type u) (_ : Field E) (a : A →+* E) (U : Frames J ι E), W.pt a U = y := by
  obtain ⟨H,q,rfl⟩ := h y
  obtain ⟨E,_,f,rfl⟩ := generic_point q
  exact ⟨E,_,_,_,(W.natural H.j H.U f).symm⟩

theorem Covered.transfer (h : W.Covered) (V : Variety o B) (v : B →+* A)
    {E' : Type u} [Field E'] {a : A →+* E} {b : A →+* E'}
    {U : Frames J ι E} {U' : Frames J ι E'} (he : W.pt a U = W.pt b U') :
    V.pt (a.comp v) U = V.pt (b.comp v) U' := by
  obtain ⟨H,q,hq⟩ := h (W.pt b U')
  obtain ⟨f,hf,fa,ft⟩ := H.through a U q (he.trans hq.symm)
  obtain ⟨g,hg,gb,gt⟩ := H.through b U' q hq.symm
  obtain ⟨D,_,_,i,j,hij⟩ := common_closed f g (congrArg PrimeSpectrum.asIdeal (hf.trans hg.symm))
  rw [← V.extend _ _ i,← V.extend _ _ j]
  have ht : transition o (change i U) (change (j.comp g) H.U) := by
    rw [← hij]
    exact (ft.map i).symm
  refine V.point_congr ?_ (ht.trans (gt.map j))
  subst a b
  exact congrArg (fun k : H.D →+* D ↦ k.comp (H.j.comp v)) hij

theorem Covered.exists_restriction (h : W.Covered) (V : Variety o B) (v : B →+* A) :
    ∃ π : W.Y → V.Y, ∀ {E : Type u} [Field E] (a : A →+* E) (U : Frames J ι E),
      π (W.pt a U) = V.pt (a.comp v) U := by
  choose E F a U ha using h.representative
  letI (y : W.Y) := F y
  exact ⟨fun y ↦ V.pt ((a y).comp v) (U y),fun _ _ ↦ h.transfer V v (ha _)⟩

end Variety

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.FlagMapContinuity
section


/-! # Continuity checked on affine trivializations of the source -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

namespace Variety
variable {V : Variety o B} {W : Variety o A}

theorem Covered.open_of_charts (h : V.Covered) (T : Set V.Y)
    (ho : ∀ H : Chart V, IsOpen (V.family H.j H.U ⁻¹' T)) : IsOpen T := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨H,q,rfl⟩ := h x
  exact ⟨_,Set.image_preimage_subset _ _,H.emb.isOpenMap _ (ho H),q,hx,rfl⟩

theorem Covered.closed_of_charts (h : V.Covered) (T : Set V.Y)
    (hc : ∀ H : Chart V, IsClosed (V.family H.j H.U ⁻¹' T)) : IsClosed T :=
  isOpen_compl_iff.mp (h.open_of_charts _ (fun H ↦ (hc H).isOpen_compl))

def Restricts (V : Variety o B) (W : Variety o A) (v : B →+* A) (π : W.Y → V.Y) : Prop :=
  ∀ {E : Type u} [Field E] (a : A →+* E) (U : Frames J ι E), π (W.pt a U) = V.pt (a.comp v) U

namespace Restricts
variable {v : B →+* A} {π : W.Y → V.Y} (h : Restricts V W v π)
include h

theorem commutes (a : A →+* T) (U : Frames J ι T) :
    π ∘ W.family a U = V.family (a.comp v) U := by
  funext q
  obtain ⟨E,_,f,rfl⟩ := generic_point q
  exact (congrArg π (W.natural a U f)).trans ((h _ _).trans (V.natural (a.comp v) U f).symm)

theorem continuous (hW : W.Covered) : Continuous π := by
  apply continuous_def.mpr
  intro t ht
  apply hW.open_of_charts
  intro H
  rw [← Set.preimage_comp,h.commutes]
  exact ht.preimage (V.family _ _).continuous

end Restricts

end Variety

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end
