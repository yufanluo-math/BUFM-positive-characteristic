import CoreBatch00359
import CoreBatch00297


-- Positive.CompatibleTameCharacter
section


/-! # Compatibility with transition maps on radical covers -/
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

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable {π : OK K} (hw : w.IsPrime) (hp : π ≠ 0)

omit [NumberField K] in
theorem compatible (a : inertia w) (i j : Level w) (n : ℕ) (hn : j.degree = n * i.degree) :
    (component hw hp i a).val = (component hw hp j a).val ^ n := by
  obtain ⟨x,hx⟩ := root_int (m:=j.degree) π
  have hy : (x ^ n) ^ i.degree = emb K π := by rw [← pow_mul,← hn,hx]
  apply Units.ext
  apply mul_left_cancel₀ (scalar_nonzero hp hy)
  rw [← component_at hp hw i hy,_root_.map_pow,component_at hp hw j hx,mul_pow,
    Units.val_pow_eq_pow_val]

def tame (hw : w.IsPrime) (hp : π ≠ 0) : inertia w →* Deck w where
  toFun a := ⟨fun i ↦ component hw hp i a,compatible hw hp a⟩
  map_one' := Subtype.ext (funext fun i ↦ map_one (component hw hp i))
  map_mul' a b := Subtype.ext (funext fun i ↦ _root_.map_mul (component hw hp i) a b)

omit [NumberField K] in
theorem determined (z z' : Deck w) (i j : Level w) (hd : i.degree ∣ j.degree)
    (he : z.val j = z'.val j) : z.val i = z'.val i := by
  obtain ⟨n,hn⟩ := hd
  rw [mul_comm] at hn
  exact Subtype.ext (by rw [z.property i j n hn,z'.property i j n hn,he])

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.SimultaneousTameSurjection
section


/-! # Surjectivity onto the full inverse limit of radical covers -/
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

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

theorem tame_onto {π : OK K} (hw : Above w v) (hp : π ≠ 0) (hπ : π ∈ v.val)
    (hu : π ∉ v.val^2) : Function.Surjective (tame hw.1 hp) := by
  intro z
  haveI := compact_inertia w
  haveI : Nonempty (Level w) := ⟨⟨1,by
    rw [Nat.cast_one]
    exact fun h ↦ hw.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩⟩
  let C (i : Level w) := {a : inertia w | (tame hw.1 hp a).val i = z.val i}
  have hc (i : Level w) : IsClosed (C i) :=
    (locally_constant (m:=i.degree) hw.1 i.property hp (root_int (m:=i.degree) π).choose_spec
      ).isClosed_fiber (z.val i)
  have hn (i : Level w) : (C i).Nonempty :=
    onto (m:=i.degree) hw.1 i.property hp hw hπ hu (root_int (m:=i.degree) π).choose_spec (z.val i)
  have hd : Directed (· ⊇ ·) C := by
    intro i j
    let k := Level.join hw.1 i j
    exact ⟨k,fun a ha ↦ determined (tame hw.1 hp a) z i k (dvd_mul_right ..) ha,
      fun a ha ↦ determined (tame hw.1 hp a) z j k (dvd_mul_left ..) ha⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hd hn (fun i ↦ (hc i).isCompact) hc
  exact ⟨a,Subtype.ext (funext (Set.mem_iInter.mp ha))⟩

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.TamePositiveOrder
section



/-! # Exact order and removal of factors prime to the place -/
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

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} [I.IsMaximal] {t π : R} {d : ℕ}

theorem positive_order (hm : t ∈ I) (hn : t ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ t ∈ I ^ d ∧ t ∉ I ^ (d+1) := by
  have h : ∃ n : ℕ, t ∉ I ^ n := by
    by_contra! h
    have he : t ∈ ⨅ i : ℕ, I ^ i := (Submodule.mem_iInf _).mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain I (Ideal.IsPrime.ne_top inferInstance),
      Ideal.mem_bot] at he
    exact hn he
  have hs := Nat.find_spec h
  have hd : 1 < Nat.find h := by
    apply lt_of_not_ge
    intro hle
    apply hs
    exact Ideal.pow_le_pow_right hle (show t ∈ I^1 by simpa using hm)
  exact ⟨Nat.find h-1,by omega,not_not.mp (Nat.find_min h (by omega)),by
    rw [Nat.sub_add_cancel hd.le];exact hs⟩

omit [I.IsMaximal] in
theorem complementary_factor (hp : π ∈ I) (hu : π ∉ I^2) :
    ∃ (J : Ideal R) (b : R), Ideal.span {π} = I * J ∧ b ∈ J ∧ b ∉ I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hp)
  have hj : ¬ J ≤ I := by
    intro he
    apply hu
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hJ,sq]
    exact mul_le_mul_left' he I
  obtain ⟨b,hb,hn⟩ := Set.not_subset.mp hj
  exact ⟨J,b,hJ,hb,hn⟩

omit [IsDedekindDomain R] in
theorem remove_unit (hh : t ∈ I ^ d) (h : t ∉ I ^ (d+1))
    {b : R} (hb : b ∉ I) : t*b ∉ I ^ (d+1) := by
  intro he
  obtain ⟨a,y,hy,h₀⟩ := Ideal.IsMaximal.exists_inv (inferInstance : I.IsMaximal) hb
  apply h
  have hl : a * (t*b) + t*y = t := by rw [mul_left_comm,← mul_add,h₀,mul_one]
  rw [← hl]
  exact (I^(d+1)).add_mem (Ideal.mul_mem_left _ _ he) (by rw [pow_succ];exact Ideal.mul_mem_mul hh hy)

end Radical

end RootAction
end BUFM.PositiveBG

end
end
