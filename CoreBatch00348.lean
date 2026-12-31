import CoreBatch00338
import CoreBatch00331
import CoreBatch00330
import CoreBatch00336
import Positive.AllPartitionsOccurAtMinimalPrimesOfTheCommutingCone
import BUFM.ArcPoints
import CoreBatch00332
import CoreBatch00341
import BUFM.FieldDuality
import CoreBatch00339
import BUFM.FrobDescent
import CoreBatch00290
import Mathlib.Topology.Instances.Matrix
import CoreBatch00303
import BUFM.FiniteSeparation
import BUFM.TameDescent
import BUFM.CompactDecomposition
import Mathlib.Algebra.Polynomial.Eval.Defs


-- Positive.ExactSequenceOrders
section



/-! # Alternating orders and finiteness consequences of ordinary duality -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {A B C D E F : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

theorem alternating {a : A →+ B} {b : B →+ C} {c : C →+ D} {d : D →+ E} {e : E →+ F}
    (hb : b.ker = a.range) (hc : c.ker = b.range) (hd : d.ker = c.range)
    (he : e.ker = d.range) (hs : Function.Surjective e) :
    Nat.card a.ker * Nat.card B * Nat.card D * Nat.card F =
      Nat.card A * Nat.card C * Nat.card E := by
  rw [card_hom a,card_hom b,card_hom c,card_hom d,card_surj e hs,hb,hc,hd,he]
  ac_rfl

theorem dual_finiteness [Finite A] (e : A ≃+ (B →+ Circle)) :
    Finite B ∧ Nat.card B = Nat.card A := by
  letI : Finite (B →+ Circle) := Finite.of_surjective _ e.surjective
  obtain ⟨f,hf⟩ := circle_bound (AlgebraicClosure ℚ) (B →+ Circle)
  letI : Finite B := Finite.of_injective (f ∘ evaluate) (hf.comp detects)
  exact ⟨inferInstance,(dual_order B).symm.trans (Nat.card_congr e.symm.toEquiv)⟩

theorem finite_preimage (f : A →+ B) [Finite f.ker] [Finite f.range] : Finite A := by
  apply (Nat.card_pos_iff.mp ?_).2
  rw [card_hom f]
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

end BUFM.CompactSupport.Segment

end
end


-- Positive.JordanPartitionsOfContractedPairsOfPrimes
section




/-! # Jordan labels on the invertible Frobenius open and under specialization -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
open MatrixTheorem

/-- The affine calculation on the invertible Frobenius open in the proof of
Thorne, Lemma 3.15(i). The two fibres are indexed separately. This definition
makes no assertion about specialization between them or about completions. -/
def Strata (I : Ideal (Polys ι A)) : Prop :=
  ∃ w : Nat.Partition (Fintype.card ι) → Ideal (Polys ι A),
    (∀ d, w d ∈ I.minimalPrimes ∧ determinant ι A ∉ w d ∧ Pattern (w d) (raw ι A true) d) ∧
    ∀ P ∈ I.minimalPrimes, determinant ι A ∉ P → ∃ d, w d = P

theorem Strata.through_identity [IsLocalRing A] [Nonempty ι] [Fact p.Prime]
    [CharP (ResidueField A) p] (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (H : Strata (closed ι a q)) :
    ∃ e : Nat.Partition (Fintype.card ι) ≃ (closed ι a q).minimalPrimes,
      ∀ d, Pattern (e d).val (raw ι A true) d := by
  obtain ⟨w,hw,hs⟩ := H
  let f (d) : (closed ι a q).minimalPrimes := ⟨w d,(hw d).1⟩
  have hf (d) : Pattern (f d).val (raw ι A true) d := (hw d).2.2
  have hj : Function.Injective f := by
    intro d b h
    exact (show Pattern (f b).val (raw ι A true) d by rw [← h]; exact hf d).unique (hf b)
  have ho : Function.Surjective f := by
    intro u
    obtain ⟨d,hd⟩ := hs _ u.property (fun hh ↦ det_not_mem hi (at_identity ha hn hq u.property hh))
    exact ⟨d,Subtype.ext hd⟩
  exact ⟨Equiv.ofBijective f ⟨hj,ho⟩,hf⟩

end BUFM.TameGeometry.JordanLabel

end


noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
theorem Strata.preserve [IsLocalRing A] [Nonempty ι] [Fact p.Prime]
    [CharP (ResidueField A) p] (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (U : Strata (alg ι A q))
    (hs : SeparatesAt (alg ι A q) (closed ι a q) (center (Cells ι) a))
    (e : Nat.Partition (Fintype.card ι) ≃ (closed ι a q).minimalPrimes)
    (he : ∀ d, Pattern (e d).val (raw ι A true) d)
    (w : Nat.Partition (Fintype.card ι) → (alg ι A q).minimalPrimes)
    (hw : ∀ d, (w d).val ≤ (e d).val) :
    ∀ d, Pattern (w d).val (raw ι A true) d := by
  obtain ⟨v,hv,ho⟩ := U
  have hc (d) := at_identity ha hn hq (e d).property
  choose f hf using fun d ↦ ho _ (w d).property (fun h ↦
    MatrixTheorem.det_not_mem hi (hc d (hw d h)))
  have hj : Function.Injective f := by
    intro i j hij
    have h₀ : (w i).val = (w j).val := by rw [← hf i, ← hf j,hij]
    exact e.injective (Subtype.ext (hs _ (w i).property _ (e i).property (hw i)
      (hc i) _ (e j).property (h₀.le.trans (hw j)) (hc j)))
  have hp (d) : Pattern (w d).val (raw ι A true) (f d) := by
    rw [← hf d]
    exact (hv _).2.2
  intro d
  have h := hp d
  rwa [no_rank_loss hj (fun b ↦ (hp b).drop (he b) (hw b)) d] at h

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.EveryJordanPartitionOccursOnTheAffineSpecialFibre
section


/-! # Passage from the commuting cone to the special fibre at the identity -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
theorem pull_minimal {S : Type u} [CommRing S] {f : A →+* S} {V : Ideal A} {W : Ideal S}
    (he : Function.Surjective f) (h : RingHom.ker f ≤ V)
    (hw : W ∈ (V.map f).minimalPrimes) : W.comap f ∈ V.minimalPrimes := by
  haveI := hw.1.1
  refine ⟨⟨Ideal.comap_isPrime _ _,Ideal.map_le_iff_le_comap.mp hw.1.2⟩,?_⟩
  intro Q hQ hle
  haveI := hQ.1
  have hk := h.trans hQ.2
  have hl := hw.2 ⟨Ideal.map_isPrime_of_surjective he hk,Ideal.map_mono hQ.2⟩
    (Ideal.map_le_iff_le_comap.mpr hle)
  exact (Ideal.comap_mono hl).trans
    ((Ideal.comap_map_of_surjective' _ he Q).le.trans (sup_le le_rfl hk))

theorem closed_has_every_pattern [IsLocalRing A] [Nonempty ι] [Fact p.Prime]
    [CharP (ResidueField A) p] (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (D : Nat.Partition (Fintype.card ι)) :
    ∃ W ∈ (closed ι a q).minimalPrimes,
      determinant ι A ∉ W ∧ Pattern W (raw ι A true) D := by
  let s := MvPolynomial.map (σ := Cells ι) (residue A)
  have hs : Function.Surjective s := MvPolynomial.map_surjective _ residue_surjective
  have hρ : RingHom.ker (residue A) = Ideal.span {a} := by
    rw [← ha]
    ext x
    exact residue_eq_zero_iff _
  have hk : RingHom.ker s ≤ closed ι a q := by
    unfold s
    rw [kernel _ hρ]
    exact le_sup_right
  obtain ⟨P,hP,hw⟩ := cone_has_every_pattern (k := ResidueField A) hn D
  have hp : P ∈ ((closed ι a q).map s).minimalPrimes := by
    unfold s
    rw [reduction_equations ha,minimal_cone hn hq]
    exact hP
  have hm := pull_minimal hs hk hp
  refine ⟨P.comap s,hm,fun hu ↦ det_not_mem hi (at_identity ha hn hq hm hu),?_⟩
  have he : s.mapMatrix (raw ι A true) = raw ι (ResidueField A) true := by
    ext i j
    simp [s,raw,mat]
  rw [pattern_comap,he]
  exact hw
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheAffineJordanStratificationOnTheWholeSpecialFibre
section





/-! # Uniqueness for the commuting cone and the labelling of the special fibre -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
theorem cone_pattern {P : Ideal (Polys ι k)}
    (hp : P ∈ (cone ι k (Fintype.card ι)).minimalPrimes) :
    ∃ D, Pattern P (raw ι k true) D := by
  obtain ⟨L,_,g,hg⟩ := field_at_prime hp.1.1
  have hw : cone ι k (Fintype.card ι) ≤ RingHom.ker g := hg ▸ hp.1.2
  obtain ⟨D,hD⟩ := partition_of_nilpotent ((cone_at_point g).mp hw).2
  exact ⟨D,by rw [← hg,pattern_iff_ranks]; exact hD⟩

theorem same_cone_prime [Nonempty ι] {P Q : Ideal (Polys ι k)}
    (hp : P ∈ (cone ι k (Fintype.card ι)).minimalPrimes)
    (hq : Q ∈ (cone ι k (Fintype.card ι)).minimalPrimes)
    {D : Nat.Partition (Fintype.card ι)}
    (hP : Pattern P (raw ι k true) D) (hQ : Pattern Q (raw ι k true) D) :
    P = Q := by
  obtain ⟨L,_,g,f,hg,hf,hc⟩ := common_field MvPolynomial.C hp.1.1 hq.1.1
  rw [← hg] at hp hP ⊢
  rw [← hf] at hq hQ ⊢
  rw [pattern_iff_ranks] at hP hQ
  have hn := ((cone_at_point g).mp hp.1.2).2
  have hm := ((cone_at_point f).mp hq.1.2).2
  obtain ⟨G,hG⟩ := matrix_conjugate_of_ranks hn hm (fun a ↦ (hP a).trans (hQ a).symm)
  exact Arc.point_eq Fintype.card_ne_zero hp hq hc G hG.symm
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
theorem closed_strata [IsLocalRing A] [Nonempty ι] [Fact p.Prime]
    [CharP (ResidueField A) p] (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t) :
    Strata (closed ι a q) := by
  choose w hw hv using closed_has_every_pattern ha hi hn hq
  refine ⟨w,fun D ↦ ⟨hw D,hv D⟩,?_⟩
  intro P hp _
  let s := MvPolynomial.map (σ := Cells ι) (residue A)
  have hs : Function.Surjective s := MvPolynomial.map_surjective _ residue_surjective
  have hρ : RingHom.ker (residue A) = Ideal.span {a} := by
    rw [← ha]
    ext x
    exact residue_eq_zero_iff _
  have hk : RingHom.ker s ≤ closed ι a q := by
    unfold s
    rw [kernel _ hρ]
    exact le_sup_right
  have hmap (Q) (hQ : Q ∈ (closed ι a q).minimalPrimes) :
      Q.map s ∈ (cone ι (ResidueField A) (Fintype.card ι)).minimalPrimes := by
    have hm := maps_minimal hs hk hQ
    unfold s at hm
    rw [reduction_equations ha,minimal_cone hn hq] at hm
    exact hm
  have hc (Q) (hQ : Q ∈ (closed ι a q).minimalPrimes) : (Q.map s).comap s = Q := by
    rw [Ideal.comap_map_of_surjective' s hs,sup_eq_left.mpr (hk.trans hQ.1.2)]
  obtain ⟨D,hD⟩ := cone_pattern (hmap P hp)
  have he : s.mapMatrix (raw ι A true) = raw ι (ResidueField A) true := by
    ext i j
    simp [s,raw,mat]
  have hW : Pattern ((w D).map s) (raw ι (ResidueField A) true) D := by
    rw [← he,← pattern_comap,hc _ (hw D)]
    exact (hv D).2
  have h' := same_cone_prime (hmap _ (hw D)) (hmap P hp) hW hD
  exact ⟨D,(hc _ (hw D)).symm.trans ((congrArg (Ideal.comap s) h').trans (hc _ hp))⟩
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.MovingAndInterpolatingTheTameIntertwiningEquation
section



/-! # Simultaneous change of basis and linear interpolation of Frobenius -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
open Arc Polynomial
variable {R S : Type u} [CommRing R] [CommRing S] {X Y N M : Matrix ι ι R}
def inner {B : Type u} [Ring B] (G : Bˣ) : B →+* B where
  toFun b := G.val * b * G.inv
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [mul_add,add_mul]
  map_mul' x y := by simp only [mul_assoc,← mul_assoc G.inv G.val, G.inv_val, one_mul]

def intertwines (q : ℕ) (X N : Matrix ι ι R) : Prop :=
  X * (1 + N) = (1 + N) ^ q * X

theorem intertwines.transform (h : intertwines q X N)
    (f : Matrix ι ι R →+* Matrix ι ι S) :
    intertwines q (f X) (f N) := by
  simpa only [intertwines,map_mul,map_add,map_pow,map_one] using
    congrArg f (show X * (1+N) = (1+N)^q * X from h)

theorem intertwines.move (G : (Matrix ι ι R)ˣ) (h : intertwines q Y (act G.val G.inv N)) :
    intertwines q (act G.inv G.val Y) N := by
  have h' := h.transform (inner G⁻¹)
  change intertwines q (act G.inv G.val Y)
    (act G.inv G.val (act G.val G.inv N)) at h'
  rwa [show act G.inv G.val (act G.val G.inv N) = N from back G⁻¹ _] at h'
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
open Arc Polynomial
variable {R S : Type u} [CommRing R] [CommRing S] {X Y N M : Matrix ι ι R}
theorem intertwines.line (hx : intertwines q X N) (hy : intertwines q Y N) :
    intertwines q (Arc.line X Y) (constant N) := by
  have h := hx.transform Polynomial.C.mapMatrix
  have h' := hy.transform Polynomial.C.mapMatrix
  unfold intertwines at *
  unfold Arc.line constant
  rw [add_mul,mul_add ((1 + C.mapMatrix N)^q),smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,h,h']

theorem endpoint_inverse {G : (Matrix ι ι R)ˣ} (f : R →+* S) {H : (Matrix ι ι S)ˣ}
    (he : f.mapMatrix G.val = H.val) : f.mapMatrix G.inv = H.inv := by
  have h₁ : f.mapMatrix G.inv * H.val = 1 := by
    rw [← he,← map_mul,G.inv_val,map_one]
  calc
    _ = f.mapMatrix G.inv * (H.val * H.inv) := by rw [H.val_inv,mul_one]
    _ = _ := by rw [← mul_assoc,h₁,one_mul]

theorem endpoint_act {G : (Matrix ι ι R)ˣ} (f : R →+* S) {H : (Matrix ι ι S)ˣ}
    (he : f.mapMatrix G.val = H.val) (N : Matrix ι ι R) :
    f.mapMatrix (inner G N) = act H.val H.inv (f.mapMatrix N) := by
  change f.mapMatrix (act G.val G.inv N) = _
  rw [map_act,he,endpoint_inverse f he]
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.RealEulerOrders
section


/-! # The archimedean Euler factor, including residue characteristic two -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


theorem real_orders [TopologicalSpace G] [DiscreteTopology G] [Finite M]
    (hc : Involution c) (A : Action G M) : h₁ A = h₂ A := by
  have h : Nat.card (cocycles A) * h₀ A = h₁ A * Nat.card M := by
    apply count_invariants
    rintro _ ⟨x,rfl⟩
    exact coboundary (.of_discrete A) x
  have e := boundary_card A
  rw [Nat.card_congr (coordinates M hc),Nat.card_prod] at e
  apply Nat.mul_right_cancel (show 0 < Nat.card M * Nat.card M from
    Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    h₁ A * (Nat.card M * Nat.card M) = Nat.card (cocycles A) * h₀ A * Nat.card M :=
      by rw [h,Nat.mul_assoc]
    _ = Nat.card (cocycles A) * (Nat.card M * h₀ A) := by ac_rfl
    _ = Nat.card (cocycles A) * (h₂ A * Nat.card (twoBoundaries A)) :=
      by rw [← second_order hc,second_card]
    _ = h₂ A * (Nat.card M * Nat.card M) := by rw [e]; ac_rfl

end BUFM.CompactSupport.AtReal

end
end


-- Positive.RealCatalogue
section




/-! # Real-place computations on the absolute decomposition groups -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

omit [NumberField K] in
theorem infinite_discrete (hπ : Continuous π) (i : L.real.W) :
    DiscreteTopology ((L.places z hπ).D (infinity i)) := by
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  change DiscreteTopology (L.infiniteGroup i)
  haveI : Finite (L.infiniteGroup i) := RealLift.finite (L.real.lift i)
  exact Finite.instDiscreteTopology

theorem infinite_order [Finite M] (hπ : Continuous π) (i : L.real.W) :
    h₁ (A.comp ((L.places z hπ).i (infinity i))) =
      h₂ (A.comp ((L.places z hπ).i (infinity i))) := by
  letI := infinite_discrete (z := z) hπ i
  exact real_orders (G := (L.places z hπ).D (infinity i)) (real_generator (L.real.lift i)) _

theorem infinite_perfect (hπ : Continuous π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (i : L.real.W) (hn : ∀ x : M, p^a • x = 0)
    {t : ClassTrace (Tate K e a) (L.places z hπ)} (ht : FaithfulInvariant t (infinity i))
    (hA : IsLocallyConstant A) (hD : IsLocallyConstant (Tate K e a)) :
    LocalPerfect t (infinity i) hA hD := by
  letI := infinite_discrete (z := z) hπ i
  apply real_perfect (real_generator (L.real.lift i)) _ hn ht
  intro w
  change toZModPow a (e (π (L.real.c i))) • w = -w
  rw [he,show cyclotomic K p (L.real.c i) = -1 from (L.real.lift i).cyclo p,
    map_neg,map_one,neg_one_smul]

end BUFM.Primes.Catalogue

end
end


-- Positive.TateCoefficientFiniteness
section


/-! # Finite Tate coefficients and primitive roots -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

theorem finite_mu (K : Type u) [Field K] [NumberField K] (p b : ℕ) [Fact p.Prime] :
    Finite (Mu K p b) := by
  let r (x : Mu K p b) : rootsOfUnity (p^b) (AlgebraicClosure K) :=
    ⟨Additive.toMul x.val,(mem_rootsOfUnity _ _).mpr (by
      rw [← toMul_nsmul, show p^b • x.val = 0 from x.property]; rfl)⟩
  exact Finite.of_injective r (fun _ _ e ↦ Subtype.ext
    (Additive.toMul.injective (congrArg Subtype.val e)))

theorem primitive_family (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∃ ξ : ℕ → AlgebraicClosure K, ∀ b, IsPrimitiveRoot (ξ b) (p^b) := by
  choose ξ h using fun b : ℕ ↦
    HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
  exact ⟨ξ,h⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.TameUniversalProperty
section


/-! # The universal property at every finite target without bounding Frobenius -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {G F : Type u} [Group G] [Group F] {p q : ℕ} {σ τ : G} {x y : F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem Coordinates.presentation (C : Coordinates p q σ τ) (F : Type u) [Group F] [Finite F] :
    Presented p q σ τ F := by
  intro x y hy h
  obtain ⟨f,hf,he⟩ := C.mapping x y hy
  have h₁ : f 1 = 1 := by simpa [word] using he (0,0)
  let u : G →* F := ⟨⟨f,h₁⟩,C.multiplicative h hf he⟩
  refine ⟨u,⟨open_iff.mpr hf,?_,?_⟩,?_⟩
  · change f σ = x
    simpa [word] using he (0,1)
  · change f τ = y
    simpa [word] using he (1,0)
  rintro v ⟨hv,hs,ht⟩
  letI : TopologicalSpace F := ⊥
  haveI : DiscreteTopology F := ⟨rfl⟩
  have hfv : (v : G → F) = f := by
    apply C.dense.equalizer (open_iff.mp hv).continuous hf.continuous
    funext a
    rw [Function.comp_apply,Function.comp_apply,he]
    simp only [word,map_mul,map_pow,hs,ht]
  exact MonoidHom.ext fun x ↦ congrFun hfv x

end BUFM.Tame

end
end


-- Positive.TameSemidirectQuotient
section



/-! # The procyclic tame quotient with its full unramified factor -/
noncomputable section
namespace BUFM.Primes
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Topology
variable {K : Type u} [Field K] [NumberField K] {p : ℕ}

structure TameQuotient (p : ℕ) (z : Frobenius K) where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  [cont : IsTopologicalGroup H]
  β : decomp z.w →* H
  onto : IsQuotientMap β
  ker : Tame.PrimeTo p β.ker
  inertia : ∀ x ∈ β.ker, InertiaAt z.w x.val
  τ : decomp z.w
  inert : InertiaAt z.w τ.val
  generated : ∀ x : decomp z.w, InertiaAt z.w x.val →
    β x ∈ closure (Subgroup.zpowers (β τ) : Set H)
  coordinates : Tame.Coordinates p (norm z.v) (β ⟨z.φ,frob_decomp z.frob⟩) (β τ)

attribute [instance] TameQuotient.group TameQuotient.top TameQuotient.cont

def SemidirectTame (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ z : Frobenius K, below z.v ≠ p → Nonempty (TameQuotient p z)

theorem SemidirectTame.presentation (T : SemidirectTame K p) : TamePresentation K p := by
  intro z hz
  obtain ⟨A⟩ := T z hz
  let b : Pair z := ⟨z.φ,A.τ.val,by rw [mul_inv_cancel]; exact (inertia z.w).one_mem,A.inert⟩
  exact ⟨b,⟨A.H,A.β,A.onto,A.ker,A.inertia,⟨z.φ,frob_decomp z.frob⟩,rfl,
    A.coordinates.action,A.coordinates.presentation,A.generated⟩⟩

end BUFM.Primes

end
end


-- Positive.RaisingAMatrixCloseToTheIdentityToTheResidueCharacteristic
section



/-! # Increasing the precision of a matrix without choosing a stable lattice -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

namespace WildKernel
variable {p n : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] {F : Type w} [Field F]

theorem expansion (b : R) (B : Matrix ι ι R) (m : ℕ) :
    ∃ Z : Matrix ι ι R,
      (1 + b • B)^m = 1 + (m:R) • (b • B) + (b*b) • Z := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨Z,hZ⟩ := ih
    refine ⟨Z + (m:R) • (B*B) + b • (Z * B),?_⟩
    rw [pow_succ,hZ,mul_add,mul_one,add_mul,add_mul,one_mul,Nat.cast_succ,add_smul,one_smul]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
    rw [mul_comm (m:R) b,← mul_assoc b b (m:R),← mul_assoc b b b]
    abel

theorem improve {b : R} (hb : b ∣ (p:R)) (m : ℕ) (B : Matrix ι ι R) :
    ∃ Z : Matrix ι ι R,
      (1 + (b^(m+1)) • B)^p = 1 + (b^(m+2)) • Z := by
  obtain ⟨C,hC⟩ := expansion (b^(m+1)) B p
  obtain ⟨t,ht⟩ := hb
  refine ⟨t • B + b^m • C,?_⟩
  have h₁ : (p:R) * b^(m+1) = b^(m+2) * t := by rw [ht]; ring
  have h₂ : b^(m+1) * b^(m+1) = b^(m+2) * b^m := by ring
  rw [hC,smul_smul,h₁,h₂,smul_add,smul_smul,smul_smul,add_assoc]

theorem iterated {b : R} (hb : b ∣ (p:R)) (B : Matrix ι ι R) (m : ℕ) :
    ∃ Z : Matrix ι ι R, (1 + b • B)^(p^m) = 1 + (b^(m+1)) • Z := by
  induction m with
  | zero => exact ⟨B,by simp⟩
  | succ m ih =>
    obtain ⟨C,hC⟩ := ih
    rw [pow_succ p,pow_mul,hC]
    exact improve hb m C

end WildKernel
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.ContractionOfThePowerMapAtAnAlgebraicProlongation
section



/-! # Contraction on matrices over a valued field from one topologically nilpotent scalar -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

namespace WildKernel
variable {p n : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] {F : Type w} [Field F]

variable (A : ValuationSubring F) (b : A)

theorem write_matrix (M : Matrix ι ι F)
    (h : ∀ i j, A.valuation ((M-1) i j) < A.valuation (b:F)) :
    ∃ B : Matrix ι ι A, M = A.subtype.mapMatrix (1 + b • B) := by
  choose B he using fun i j ↦ (A.valuation_le_iff _ _).mp (h i j).le
  refine ⟨B,?_⟩
  rw [map_add,map_one,add_comm,← sub_eq_iff_eq_add]
  ext i j
  change (M-1) i j = A.subtype (b * B i j)
  rw [mul_comm,map_mul]
  exact (he i j).symm

theorem contracts (hb : b ∣ (p:A))
    (ht : ∀ γ : A.ValueGroupˣ, ∃ m : ℕ, ∀ a ≥ m, A.valuation ((b:F)^a) < γ)
    (M : Matrix ι ι F) (h : ∀ i j, A.valuation ((M-1) i j) < A.valuation (b:F)) :
    letI := Valued.mk' A.valuation
    Tendsto (fun m : ℕ ↦ M^(p^m)) atTop (𝓝 1) := by
  letI := Valued.mk' A.valuation
  obtain ⟨B,rfl⟩ := write_matrix A b M h
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  intro U hU
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hU
  obtain ⟨m,hm⟩ := ht γ
  rw [Filter.mem_map]
  filter_upwards [eventually_ge_atTop m] with a ha
  apply hγ
  obtain ⟨Z,hZ⟩ := iterated hb B a
  change A.valuation (((A.subtype.mapMatrix (1 + b • B))^(p^a)) i j - (1 : Matrix ι ι F) i j) < _
  rw [← map_pow,hZ,map_add,map_one,Matrix.add_apply,add_sub_cancel_left]
  change A.valuation (A.subtype (b^(a+1) * Z i j)) < _
  rw [map_mul,map_pow,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (A.valuation_le_one _))
    (hm (a+1) (by omega))

end WildKernel
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.AnOpenSetOfMatricesContractingUnderPowersOfTheCoefficientPrime
section



/-! # One neighbourhood at each coefficient prolongation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

namespace WildKernel
variable {p n : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] {F : Type w} [Field F]

open Coefficient IsDiscreteValuationRing
variable {V : Curves.Valuation.{u} p}

theorem neighbourhood (C : Coefficient.Comparison V.D) :
    letI := Valued.mk' C.A.valuation
    ∃ U : Set (Matrix ι ι (Closure V.D)), IsOpen U ∧ 1 ∈ U ∧
      ∀ M ∈ U, Tendsto (fun m : ℕ ↦ M^(p^m)) atTop (𝓝 1) := by
  letI := Valued.mk' C.A.valuation
  obtain ⟨π,hπ⟩ := exists_irreducible V.D
  let f : V.D →+* C.A := (algebraMap V.D (Closure V.D)).codRestrict C.A.toSubring C.bounded
  have hd : f π ∣ (p:C.A) := by
    rw [← map_natCast f]
    apply map_dvd
    rw [← Ideal.mem_span_singleton,← (irreducible_iff_uniformizer π).mp hπ,
      ← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
  haveI := closure_algebraic V.D
  have ht : ∀ γ : C.A.ValueGroupˣ, ∃ m : ℕ, ∀ a ≥ m, C.A.valuation (((f π):Closure V.D)^a) < γ := by
    intro γ
    obtain ⟨m,hm⟩ := power_bound hπ C.loc γ
    refine ⟨m,fun a ha ↦ ?_⟩
    change C.A.valuation ((algebraMap V.D (Closure V.D) π)^a) < _
    rw [← map_pow]
    exact hm _ (pow_dvd_pow _ ha)
  refine ⟨{M | ∀ i j, C.A.valuation ((M-1) i j) < C.A.valuation (f π)},?_,?_,
    contracts C.A (f π) hd ht⟩
  · simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (Valued.isOpen_ball _ _).preimage
      ((continuous_id.sub continuous_const).matrix_elem i j)
  · intro i j
    rw [sub_self,Matrix.zero_apply,map_zero]
    have hf : (f π : Closure V.D) ≠ 0 := fun h ↦
      hπ.ne_zero (closure_injective V.D (h.trans (map_zero _).symm))
    exact lt_of_le_of_ne bot_le (C.A.valuation.ne_zero_iff.mpr hf).symm

end WildKernel
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.ContractionAtPrimeToPElementsInACompactGaloisImage
section




/-! # Contracting elements of prime-to-p order in a compact group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

namespace WildKernel
variable {p n : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] {F : Type w} [Field F]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {L : Type v} [Group L] {X : Type w} [TopologicalSpace X] [T2Space X]
  {r : G →* L} {f : L → X} {x : G}

theorem kill (hf : Function.Injective f) (hr : Continuous (f ∘ r))
    (hp : ∀ H : Subgroup G, H.Normal → IsOpen (H : Set G) → ∃ m : ℕ, m.Coprime p ∧ x^m ∈ H)
    (ht : Tendsto (fun a : ℕ ↦ f (r (x^(p^a)))) atTop (𝓝 (f 1))) : r x = 1 := by
  by_contra hn
  have h₀ : (1:G) ∈ (f ∘ r) ⁻¹' ({f (r x)}ᶜ : Set X) := by
    change f (r 1) ≠ f (r x)
    rw [map_one]
    exact hf.ne (Ne.symm hn)
  obtain ⟨D,hD⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (isClosed_singleton.isOpen_compl.preimage hr) h₀
  let H := (D.toSubgroup.map r).comap r
  have ho : IsOpen (H : Set G) :=
    Subgroup.isOpen_mono (show D.toSubgroup ≤ H from Subgroup.le_comap_map _ _) D.isOpen
  haveI : H.Normal := by
    dsimp only [H]
    rw [Subgroup.comap_map_eq]
    infer_instance
  have h₁ : f (1:L) ∈ ((f ∘ r) '' (H : Set G)ᶜ)ᶜ := by
    rintro ⟨g,hg,he⟩
    apply hg
    exact ⟨1,D.toSubgroup.one_mem,(map_one r).trans (hf he).symm⟩
  have hc := (ho.isClosed_compl.isCompact.image hr).isClosed
  obtain ⟨a,ha⟩ := (ht.eventually (hc.isOpen_compl.mem_nhds h₁)).exists
  have hu : x^(p^a) ∈ H := by
    apply Classical.byContradiction
    intro he
    exact ha ⟨x^(p^a),he,rfl⟩
  obtain ⟨m,hm,hy⟩ := hp H inferInstance ho
  let q := QuotientGroup.mk' H
  have hd : orderOf (q x) ∣ m.gcd (p^a) := Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hy))
    (orderOf_dvd_of_pow_eq_one (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hu))
  rw [(hm.pow_right a).gcd_eq_one,Nat.dvd_one] at hd
  obtain ⟨y,hy,he⟩ := (show x ∈ H from (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp hd))
  exact hD hy (congrArg f he)

end WildKernel
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.FiniteImageOfAContinuousProPrimeToPSubgroupWithoutACompactLattice
section



/-! # Finite image of the prime-to-p subgroup in any continuous algebraic p-adic representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Topology Filter
open scoped Classical
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000

namespace WildKernel
variable {p n : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    {R : Type v} [CommRing R] {F : Type w} [Field F]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {L : Type v} [Group L] {X : Type w} [TopologicalSpace X] [T2Space X]
  {r : G →* L} {f : L → X} {x : G}

variable {Z : Type u} [Group Z] [TopologicalSpace Z] {i : Z →* G}

theorem finite_image (hf : Function.Injective f) (hr : Continuous (f ∘ r))
    (hi : Continuous i) (hp : Tame.PrimeTo p Z)
    (h : ∃ U : Set X, IsOpen U ∧ f 1 ∈ U ∧
      ∀ l : L, f l ∈ U → Tendsto (fun m : ℕ ↦ f (l^(p^m))) atTop (𝓝 (f 1))) :
    (Set.range (r.comp i)).Finite := by
  obtain ⟨U,ho,hu,ht⟩ := h
  obtain ⟨D,hD⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (ho.preimage hr) (by change f (r 1) ∈ U; rwa [map_one])
  let q := (QuotientGroup.mk' D.toSubgroup).comp i
  have hk : q.rangeRestrict.ker ≤ (r.comp i).ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro z hz
    have hd : i z ∈ D.toSubgroup := (QuotientGroup.eq_one_iff _).mp hz
    apply kill (p:=p) (x:=i z) hf hr
    · intro H hN hO
      obtain ⟨a,ha,he⟩ := hp (H.comap i) inferInstance (hO.preimage hi) z
      exact ⟨a,ha,by rw [← map_pow]; exact he⟩
    simpa only [map_pow] using ht _ (hD hd)
  haveI := D.toSubgroup.quotient_finite_of_isOpen D.isOpen
  let l := MonoidHom.liftOfSurjective q.rangeRestrict q.rangeRestrict_surjective (⟨r.comp i,hk⟩ :
    {g : Z →* L // q.rangeRestrict.ker ≤ g.ker})
  have he : l.comp q.rangeRestrict = r.comp i := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective q.rangeRestrict q.rangeRestrict_surjective).symm_apply_apply
      (⟨r.comp i,hk⟩ : {g : Z →* L // q.rangeRestrict.ker ≤ g.ker}))
  rw [← he]
  exact (Set.finite_range l).subset fun _ ⟨z,hz⟩ ↦ ⟨_,hz⟩

open Coefficient
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
omit [CharZero V.D] in
theorem finite_matrix (C : Coefficient.Comparison V.D)
    (t : G →* GL ι (Closure V.D))
    (hc : letI := Valued.mk' C.A.valuation
          Continuous fun x ↦ (t x).val)
    (hi : Continuous i) (hp : Tame.PrimeTo p Z) :
    (Set.range (t.comp i)).Finite := by
  letI := Valued.mk' C.A.valuation
  apply finite_image (r:=t) (f:=Units.val) (fun _ _ h ↦ Units.ext h) hc hi hp
  obtain ⟨U,ho,hu,ht⟩ := neighbourhood (ι:=ι) C
  exact ⟨U,ho,hu,fun l hl ↦ by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using ht _ hl⟩

end WildKernel
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.ContinuityOnPolynomials
section



/-! # Locally constant ring actions on polynomial coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

structure Action (G R : Type u) [Group G] [TopologicalSpace G] [CommRing R] where
  act : G → R →+* R
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  lc : ∀ x, IsLocallyConstant fun a ↦ act a x

namespace Action
variable (A : Action G R)

def polynomial : Action G R[X] where
  act a := mapRingHom (A.act a)
  one x := by
    ext i
    change (x.map _).coeff i = _
    rw [coeff_map,A.one]
  mul a b x := by
    ext i
    change (x.map _).coeff i = ((x.map _).map _).coeff i
    rw [coeff_map,coeff_map,coeff_map,A.mul]
  lc x := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    let S := Finset.range (x.natDegree+1)
    refine ⟨⋂ i ∈ S, {b | A.act b (x.coeff i) = A.act a (x.coeff i)},
      isOpen_biInter_finset (fun i _ ↦ (A.lc _).isOpen_fiber _),
      Set.mem_iInter₂.mpr (fun _ _ ↦ rfl),?_⟩
    intro b hb
    change x.map (A.act b) = x.map (A.act a)
    conv_lhs => rhs; rw [x.as_sum_range_C_mul_X_pow]
    conv_rhs => rhs; rw [x.as_sum_range_C_mul_X_pow]
    rw [Polynomial.map_sum,Polynomial.map_sum]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have he : A.act b (x.coeff i) = A.act a (x.coeff i) := Set.mem_iInter₂.mp hb i hi
    rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,he,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_X]

end Action

end RootAction
end BUFM.PositiveBG

end
end
