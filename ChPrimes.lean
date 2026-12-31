import ChResidue
import BUFM.FrobeniusPlace




noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}

variable {S : Finset (Place K)} {M : Ideal (𝓞 K)}

def pid (v : Place K) : Ideal (𝓞 K) := v.val

theorem pid_prime (v : Place K) : Prime (pid v) :=
  (Ideal.prime_iff_isPrime (show pid v ≠ ⊥ from v.property.2)).mpr v.property.1

theorem pid_inj : Function.Injective (pid (K:=K)) := fun _ _ e ↦ Subtype.ext e

theorem N_pid (v : Place K) : N (pid v) = Primes.norm v := by
  rw [N,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  rfl

theorem avoids_pid (v : Place K) : avoids pid S (pid v) ↔ v ∉ S := by
  constructor
  · exact fun h hv ↦ h v hv dvd_rfl
  · intro h w hw hd
    have e := pid_inj (associated_iff_eq.mp
      (((pid_prime w).dvd_prime_iff_associated (pid_prime v)).mp hd))
    exact h (e ▸ hw)

theorem prime_pid (hp : Prime I) : ∃ v : Place K, pid v = I :=
  ⟨⟨I,(Ideal.prime_iff_isPrime hp.ne_zero).mp hp,hp.ne_zero⟩,rfl⟩

abbrev outside (S : Finset (Place K)) := {v : Place K // v ∉ S}
def indexP (S : Finset (Place K)) (v : outside S) : Ideal (𝓞 K) := pid v.val

theorem index_inj (S : Finset (Place K)) : Function.Injective (indexP S) :=
  fun _ _ e ↦ Subtype.ext (pid_inj e)

theorem index_prime (S : Finset (Place K)) : ∀ v, Prime (indexP S v) :=
  fun v ↦ pid_prime v.val

theorem sift_covers (S : Finset (Place K)) (a : Ideal (𝓞 K) →*₀ ℂ) :
    Covers (sift pid_prime S a) (indexP S) := by
  intro I hI h
  obtain ⟨v,rfl⟩ := prime_pid hI
  have h' : avoids pid S (pid v) := by
    by_contra hn
    exact h (if_neg hn)
  exact ⟨⟨v,(avoids_pid v).mp h'⟩,rfl⟩

theorem finite_dvd (hM : M ≠ 0) : {v : Place K | pid v ∣ M}.Finite := by
  open UniqueFactorizationMonoid in
    apply Set.Finite.subset
      ((normalizedFactors M).toFinset.finite_toSet.preimage pid_inj.injOn)
    intro v hv
    change pid v ∈ (normalizedFactors M).toFinset
    rw [Multiset.mem_toFinset,mem_normalizedFactors_iff hM]
    exact ⟨pid_prime _, hv⟩

theorem shift_avoids (hJ : J ≠ 0) (hM : ∀ v ∈ S, M ≤ pid v)
    {x t : 𝓞 K} (hx : x ∈ J) (ht : t ∈ M*J) :
    avoids pid S (idx J (x+t)) ↔ avoids pid S (idx J x) := by
  have hy : x+t ∈ J := J.add_mem hx (Ideal.mul_le_left ht)
  have e (v : Place K) (hv : v ∈ S) : pid v ∣ idx J (x+t) ↔ pid v ∣ idx J x := by
    rw [idx_dvd hJ hy,idx_dvd hJ hx]
    have htv : t ∈ pid v * J := (mul_le_mul_right' (hM v hv) J) ht
    exact (pid v * J).add_mem_iff_left htv
  exact ⟨fun h v hv hd ↦ h v hv ((e v hv).mpr hd),
    fun h v hv hd ↦ h v hv ((e v hv).mp hd)⟩

end BUFM.Cheb
end

