import Positive.ACommutingDetectorControlsTheTameRanksInEveryCharacteristic
import CoreBatch00348
import BUFM.SeparationAt
import CoreBatch00336


-- Positive.SeparationOfTheSpecialGenericPointsByTheTameRankTests
section




/-! # The affine separation statement without any special fibre assumption -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module IsLocalRing Geometry Curves MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {a : A} {p h q : ℕ}
variable [IsLocalRing A] [Nonempty ι] [Fact p.Prime] [CharP (ResidueField A) p]
theorem special_detector (ha : maximalIdeal A = Ideal.span {a})
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (D : Nat.Partition (Fintype.card ι)) :
    ∃ w : Polys ι A →+* AlgebraicClosure (ResidueField A), closed ι a q ≤ RingHom.ker w ∧
      Detects (p^h) (w.mapMatrix (1 + raw ι A false)) (w.mapMatrix (raw ι A true)) ∧
      Pattern (RingHom.ker w) (raw ι A true) D := by
  let L := AlgebraicClosure (ResidueField A)
  obtain ⟨F,N,_,hc,hz,hd,hr⟩ := detecting_matrices L (p := p) D h
  let c := (algebraMap (ResidueField A) L).comp (residue A)
  let w := coordinates c F N
  have hw : alg ι A q ≤ RingHom.ker w := by
    rw [alg_at_point]
    unfold w
    rw [coordinates_x,coordinates_j,intertwines,power_fixed hn hq hz]
    rw [mul_add,add_mul,mul_one,one_mul,hc.eq]
    exact ⟨rfl,hz⟩
  have h₀ : residue A a = 0 := (residue_eq_zero_iff _).mpr
    (by rw [ha]; exact Ideal.subset_span (Set.mem_singleton _))
  have h₁ : scalar (Cells ι) a ∈ RingHom.ker w := by
    rw [RingHom.mem_ker]
    unfold w coordinates scalar
    rw [MvPolynomial.eval₂Hom_C]
    exact (congrArg (algebraMap _ L) h₀).trans (map_zero _)
  refine ⟨w,sup_le hw ((Ideal.span_singleton_le_iff_mem _).mpr h₁),?_,?_⟩
  · unfold w
    rw [coordinates_j,coordinates_x]
    exact hd
  · unfold w
    rw [pattern_iff_ranks,coordinates_j]
    exact hr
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
variable [IsLocalRing A] [Nonempty ι] [Fact p.Prime] [CharP (ResidueField A) p]
/-- Every prescribed Jordan type occurs at a point through which
even mixed-characteristic generalizations have that very type. -/
theorem rigid_detector (ha : maximalIdeal A = Ideal.span {a}) (hh : 0 < h)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (D : Nat.Partition (Fintype.card ι)) :
    ∃ J : Ideal (Polys ι A), J.IsPrime ∧ closed ι a q ≤ J ∧
      ∀ P : Ideal (Polys ι A), P.IsPrime → alg ι A q ≤ P → P ≤ J →
        Pattern P (raw ι A true) D := by
  obtain ⟨w,hw,hd,hD⟩ := special_detector ha hn hq D
  refine ⟨RingHom.ker w,RingHom.ker_isPrime w,hw,fun P hp h₀ h₁ ↦ ?_⟩
  obtain ⟨K,_,f,hf⟩ := field_at_prime hp
  rw [← hf] at h₀ h₁ ⊢
  have he : (q : AlgebraicClosure (ResidueField A)) = 1 := by
    obtain ⟨t,rfl⟩ := hq
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,CharP.cast_eq_zero _ p,
      zero_pow hh.ne',zero_mul,add_zero]
  obtain ⟨ht,hz⟩ := (alg_at_point f).mp h₀
  rw [pattern_iff_ranks] at hD ⊢
  exact fun b ↦ (ranks_of_tame_detection h₁ _ _ ht (pow_eq_zero_of_le hn hz) he hd b).trans
    (hD b)

theorem all_generalizations_of_special_primes
    (ha : maximalIdeal A = Ideal.span {a}) (hh : 0 < h)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (e : Nat.Partition (Fintype.card ι) ≃ (closed ι a q).minimalPrimes)
    (he : ∀ d, Pattern (e d).val (raw ι A true) d)
    (D : Nat.Partition (Fintype.card ι)) {P : Ideal (Polys ι A)}
    (hp : P.IsPrime) (h₀ : alg ι A q ≤ P) (h₁ : P ≤ (e D).val) :
    Pattern P (raw ι A true) D := by
  obtain ⟨J,hJ,hW,hT⟩ := rigid_detector ha hh hn hq D
  haveI := hJ
  obtain ⟨Q,hQ,hQJ⟩ := Ideal.exists_minimalPrimes_le hW
  obtain ⟨b,hb⟩ := e.surjective ⟨Q,hQ⟩
  have hQ' : Pattern Q (raw ι A true) b := by
    simpa only [hb] using he b
  have hbd := hQ'.unique (hT Q hQ.1.1 (le_sup_left.trans hQ.1.2) hQJ)
  rw [hbd] at hb
  rw [hb] at h₁
  exact hT P hp h₀ (h₁.trans hQJ)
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
variable [IsLocalRing A] [Nonempty ι] [Fact p.Prime] [CharP (ResidueField A) p]
/-- Over the entire polynomial presentation the incidence with a special
generic point already fixes the Jordan partition. -/
theorem affine_separation (ha : maximalIdeal A = Ideal.span {a})
    (hi : Irreducible a) (hh : 0 < h) (hn : Fintype.card ι ≤ p ^ h)
    (hq : ∃ t : ℕ, q = 1 + p ^ h*t) :
    Separates (alg ι A q) (closed ι a q) := by
  obtain ⟨e,he⟩ := (closed_strata ha hi hn hq).through_identity ha hi hn hq
  intro P hp Q hQ hPQ R hR hPR
  obtain ⟨D,hD⟩ := e.surjective ⟨Q,hQ⟩
  obtain ⟨C,hC⟩ := e.surjective ⟨R,hR⟩
  have hD' := all_generalizations_of_special_primes ha hh hn hq e he D hp.1.1 hp.1.2
    (by rw [hD]; exact hPQ)
  have hC' := all_generalizations_of_special_primes ha hh hn hq e he C hp.1.1 hp.1.2
    (by rw [hC]; exact hPR)
  exact congrArg Subtype.val (hD.symm.trans ((congrArg e (hD'.unique hC')).trans hC))

theorem affine_separation_at_vertex (ha : maximalIdeal A = Ideal.span {a})
    (hi : Irreducible a) (hh : 0 < h) (hn : Fintype.card ι ≤ p ^ h)
    (hq : ∃ t : ℕ, q = 1 + p ^ h*t) :
    SeparatesAt (alg ι A q) (closed ι a q) (center (Cells ι) a) :=
  fun P hp Q hQ hPQ _ R hR hPR _ ↦ affine_separation ha hi hh hn hq P hp Q hQ hPQ R hR hPR
end BUFM.TameGeometry.JordanLabel
end
end


-- Positive.OldFromMatrixTheorems
section



/-! # Deriving the local branch criteria from the published matrix assertions -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {P Q I J : Ideal R} {a : A} {π x : R} {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {p q h : ℕ} {α : ι → A}


variable [Fact p.Prime]

theorem Thorne.old (t : Thorne.{u} p) : OldInputs.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ a q h α ha ht
  obtain ⟨b,hb⟩ := ht.tame
  have hm : q-1 = p^h*b := by omega
  have hd : p ∣ q-1 := by rw [hm]; exact dvd_mul_of_dvd_left (dvd_pow_self p ht.positive.ne') _
  have hq : q ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hd).symm
  obtain ⟨r,z⟩ := t (ι := ι) ha ht.norm hq
  have ha' := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ha
  have hα (i) : residue A (α i) = 1 := by
    rw [← sub_eq_zero,← map_one (residue A),← map_sub,residue_eq_zero_iff,ha']
    exact ht.reduce ha' i
  have hc (i) : α i ^ (q-1) = 1 := by rw [hm,pow_mul,ht.roots,one_pow]
  have d := z α ht.distinct hα hc
  rw [all_distinct] at d
  rw [all_trivial] at r
  exact ⟨⟨JordanLabel.affine_separation_at_vertex ha' ha ht.positive ht.bound ht.tame,whole r.horizontal,lifts r.unique⟩,
    ⟨whole d.horizontal,single d.irreducible⟩⟩

end BUFM.TameGeometry.MatrixTheorem

end
end
