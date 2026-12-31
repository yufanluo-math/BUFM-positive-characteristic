import PencilCurveLift

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

def standard (R : Type u) [CommRing R] [Nontrivial R] (m : ℕ) [NeZero m] :
    Basis (Fin m) R[X] (RingAt R m) :=
  (canonicalBasis R m).basis.reindex (finCongr (show (canonicalBasis R m).dim = m from Plane.degree R m))

theorem standard_eq (j : Fin m) : standard R m j = y R m ^ (j:ℕ) := by
  rw [standard,Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def row (f : RingAt R m) (j : Fin m) := (standard R m).repr f j
def term (f : RingAt R m) (j : Fin m) (i : ℕ) := (row f j).coeff i

theorem row_mul (p : R[X]) (f : RingAt R m) (j : Fin m) :
    row (AdjoinRoot.of (equation R m) p * f) j = p * row f j := by
  rw [←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,row,map_smul,Finsupp.smul_apply,smul_eq_mul];rfl

theorem row_mono (z : R) (i : ℕ) (u j : Fin m) :
    row (base R m z * x R m ^ i * y R m ^ (u:ℕ)) j =
      if u=j then C z * X ^ i else 0 := by
  rw [←standard_eq,base,RingHom.comp_apply,x,←map_pow,←map_mul,row_mul,row,Basis.repr_self_apply]
  split <;> simp

theorem term_mono (z : R) (k i : ℕ) (u j : Fin m) :
    term (base R m z * x R m ^ k * y R m ^ (u:ℕ)) j i =
      if u=j then (if i=k then z else 0) else 0 := by
  rw [term,row_mono]
  split <;> simp [coeff_C_mul_X_pow]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

def entries (j : Fin m) (i : ℕ) : RingAt R m →+ R where
  toFun f := term f j i
  map_zero' := by simp [term,row]
  map_add' := by intros; simp [term,row]

theorem term_sum {I : Type*} (s : Finset I) (f : I → RingAt R m) (j : Fin m) (i : ℕ) :
    term (∑ x ∈ s, f x) j i = ∑ x ∈ s, term (f x) j i := map_sum (entries j i) f s

theorem term_X (n : ℕ) (f : RingAt R m) (j : Fin m) (i : ℕ) :
    term (x R m ^ n * f) j i = if n ≤ i then term f j (i-n) else 0 := by
  rw [term,x,←map_pow,row_mul,coeff_X_pow_mul']
  rfl

def expandAt (c : Fin m → ℕ → R) (N : ℕ) : RingAt R m :=
  ∑ j : Fin m, ∑ i ∈ range N, base R m (c j i) * x R m ^ i * y R m ^ (j:ℕ)

theorem term_expand (c : Fin m → ℕ → R) (N : ℕ) (j : Fin m) (i : ℕ) :
    term (expandAt c N) j i = if i<N then c j i else 0 := by
  rw [expandAt,term_sum,Finset.sum_eq_single_of_mem j (mem_univ _)]
  · rw [term_sum]; simp [term_mono]
  · intro u _ hu
    simp [term_sum,term_mono,hu]

theorem entries_eq {a b : RingAt R m} (he : ∀ j i, term a j i = term b j i) : a=b := by
  apply (standard R m).repr.injective
  ext j i
  exact he j i


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

theorem expand_eq (f : RingAt R m) {N : ℕ} (hf : ∀ j i, N ≤ i → term f j i = 0) :
    expandAt (term f) N = f := by
  apply entries_eq
  intro j i
  rw [term_expand]
  split
  · rfl
  · exact (hf _ _ (by omega)).symm

theorem bounded (f : RingAt R m) :
    ∃ N : ℕ, ∀ j i, N ≤ i → term f j i = 0 := by
  refine ⟨(univ : Finset (Fin m)).sup (fun j => (row f j).natDegree) + 1,?_⟩
  intro j i hi
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    (Finset.le_sup (f:=fun j => (row f j).natDegree) (mem_univ j)) hi)

theorem expansion (f : RingAt R m) : ∃ N, f = expandAt (term f) N := by
  obtain ⟨N,hN⟩ := bounded f
  exact ⟨N,(expand_eq f hN).symm⟩

def coeffMap (ν : R →+* S) (m : ℕ) : RingAt R m →+* RingAt S m :=
  point ((base S m).comp ν) (x S m) (y S m) (curve S m)

@[simp] theorem coeffMap_x (ν : R →+* S) : coeffMap ν m (x R m) = x S m := point_x ..
@[simp] theorem coeffMap_y (ν : R →+* S) : coeffMap ν m (y R m) = y S m := point_y ..
@[simp] theorem coeffMap_base (ν : R →+* S) (c : R) :
    coeffMap ν m (base R m c) = base S m (ν c) := point_base ..

theorem coeffMap_expand (ν : R →+* S) (c : Fin m → ℕ → R) (N : ℕ) :
    coeffMap ν m (expandAt c N) = expandAt (fun j i => ν (c j i)) N := by
  simp only [expandAt,map_sum,map_mul,map_pow,coeffMap_base,coeffMap_x,coeffMap_y]

theorem term_map [Nontrivial S] (ν : R →+* S) (f : RingAt R m) (j : Fin m) (i : ℕ) :
    term (coeffMap ν m f) j i = ν (term f j i) := by
  obtain ⟨N,hN⟩ := expansion f
  rw [hN,coeffMap_expand,term_expand,term_expand]
  split <;> simp


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable [Nontrivial R] [NeZero m]
open Finset

variable [Nontrivial S] (ν : R →+* S)

theorem cmap_inj (m : ℕ) [NeZero m] (hν : Injective ν) : Injective (coeffMap ν m) := by
  intro f g h
  apply entries_eq
  intro j i
  apply hν
  rw [←term_map,←term_map,h]

theorem cmap_surj (m : ℕ) [NeZero m] (hν : Surjective ν) : Surjective (coeffMap ν m) := by
  intro f
  obtain ⟨N,hN⟩ := expansion f
  choose c hc using hν
  exact ⟨expandAt (fun j i => c (term f j i)) N,by rw [coeffMap_expand];simp only [hc]; exact hN.symm⟩

theorem term_base_mul (c : R) (f : RingAt R m) (j : Fin m) (i : ℕ) :
    term (base R m c * f) j i = c * term f j i := by
  rw [term,base,RingHom.comp_apply,row_mul,coeff_C_mul]
  rfl

theorem dvd_base {f : RingAt R m} {π : R} (h : ∀ j i, π ∣ term f j i) :
    base R m π ∣ f := by
  obtain ⟨N,hN⟩ := bounded f
  choose c hc using h
  refine ⟨expandAt c N,entries_eq ?_⟩
  intro j i
  rw [term_base_mul,term_expand]
  split
  · exact hc j i
  · exact (hN j i (by omega)).trans (mul_zero _).symm

theorem cmap_ker {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a) (f : RingAt R m) :
    coeffMap ν m f = 0 ↔ base R m π ∣ f := by
  refine ⟨fun hf => dvd_base ?_,?_⟩
  · intro j i
    rw [←hπ,←term_map,hf]; simp [term,row]
  · rintro ⟨g,hg⟩
    rw [hg,map_mul,coeffMap_base,(hπ _).mpr (dvd_refl _),map_zero,zero_mul]

theorem x_reg : x R m ∈ (RingAt R m)⁰ := by
  intro f hf
  apply entries_eq
  intro j i
  have he := term_X 1 f j (i+1)
  rw [pow_one,mul_comm,hf,if_pos (by omega),Nat.add_sub_cancel] at he
  simpa [term,row] using he.symm


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.cmap_ker
