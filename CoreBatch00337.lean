import CoreBatch00330
import CoreBatch00329
import CoreBatch00316
import CoreBatch00327
import CoreBatch00334
import Mathlib.Data.Matrix.Rank


-- Positive.AssociatedAtPrime
section



/-! # At an associated prime the localized class has a nonzero socle -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


open IsLocalization

theorem associated_at_prime [P.IsPrime] (hp : P ∈ associated I) :
    ¬ RegularLength (Ideal.map (localMap P) I) (n+1) := by
  obtain ⟨_,t,_,he⟩ := hp
  let q := localMap P
  let R := Localization.AtPrime P
  have ht : q t ∉ Ideal.map q I := by
    rw [show q t = mk' R t (1 : P.primeCompl) from (mk'_one _ _).symm,
      mk'_mem_map_algebraMap_iff]
    rintro ⟨d,hd,hd'⟩
    exact hd (show d ∈ P from he ▸ mem_colon.mpr hd')
  have hm : maximalIdeal R ≤ colon (Ideal.map q I) (q t) := by
    refine le_trans (show maximalIdeal R ≤ Ideal.map q P from
      le_of_eq Localization.AtPrime.map_eq_maximalIdeal.symm) (Ideal.map_le_iff_le_comap.mpr ?_)
    intro d hd
    rw [Ideal.mem_comap,mem_colon,← map_mul]
    exact Ideal.mem_map_of_mem q (mem_colon.mp (show d ∈ colon I t from he.symm ▸ hd))
  rintro ⟨a,ha,h⟩
  apply ht
  apply ha
  rw [mem_colon,mul_comm]
  exact mem_colon.mp (hm h.closed)

end BUFM.Geometry.FlatCut

end
end


-- Positive.LocalizedLengthBound
section



/-! # A lower bound for depth at all primes above the final ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


def LocalLength (I J : Ideal A) (n : ℕ) :=
  ∀ (P : Ideal A) [P.IsPrime], J ≤ P → RegularLength (Ideal.map (localMap P) I) n

theorem LocalLength.perturb [IsNoetherianRing A] (h : LocalLength I (aug J a) (n+1)) :
    ∃ t ∈ J, RegularMod I (a+t) := by
  let hf := associated_finite I
  have hd : ∀ P ∈ hf.toFinset, P.IsPrime ∧ ¬ aug J a ≤ P := by
    intro P hp
    have ha := hf.mem_toFinset.mp hp
    haveI := ha.1
    exact ⟨ha.1,fun he ↦ associated_at_prime ha (h P he)⟩
  obtain ⟨t,ht,he⟩ := avoid_coset hd
  exact ⟨t,ht,regular_of_avoids (fun P hp ↦ he P (hf.mem_toFinset.mpr hp))⟩

theorem regular_at_prime [P.IsPrime] (h : RegularMod I a) :
    RegularMod (Ideal.map (localMap P) I) (localMap P a) := by
  let R := Localization.AtPrime P
  intro t ht
  obtain ⟨x,s,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl t
  rw [mem_colon,show localMap P a = IsLocalization.mk' R a (1 : P.primeCompl)
    from (IsLocalization.mk'_one _ _).symm,← IsLocalization.mk'_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff] at ht
  obtain ⟨d,hd,he⟩ := ht
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  exact ⟨d,hd,h (mem_colon.mpr (by rwa [mul_assoc]))⟩

theorem LocalLength.drop [IsNoetherianRing A] (h : LocalLength I J (n+1))
    (ha : RegularMod I a) (hj : a ∈ J) : LocalLength (aug I a) J n := by
  intro P hp he
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a).mpr (he hj)
  rw [aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  exact (h P he).drop (regular_at_prime ha) hm

end BUFM.Geometry.FlatCut

end
end


-- Positive.OrderedCut
section


/-! # Ordered cuts modulo an ideal and their recursive description -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


def InOrder (I : Ideal A) (y : Fin n → A) := ∀ j, RegularMod (I ⊔ preceding y j.val) (y j)

theorem equations_cons : equations (Fin.cons a y : Fin (n+1) → A) =
    Ideal.span {a} ⊔ equations y := by
  rw [← last,cons_prefix _ _ le_rfl,last]

theorem total_cons : I ⊔ equations (Fin.cons a y : Fin (n+1) → A) =
    aug I a ⊔ equations y := by
  rw [equations_cons,← sup_assoc,aug]

theorem cons_in_order :
    InOrder I (Fin.cons a y : Fin (n+1) → A) ↔ RegularMod I a ∧ InOrder (aug I a) y := by
  constructor
  · intro h
    constructor
    · have ht := h 0
      rwa [Fin.val_zero,zero,sup_bot_eq,Fin.cons_zero] at ht
    · intro j
      have ht := h j.succ
      rwa [Fin.val_succ,cons_prefix _ _ j.isLt.le,← sup_assoc,Fin.cons_succ] at ht
  · rintro ⟨ha,h⟩ j
    cases j using Fin.cases with
    | zero => rwa [Fin.val_zero,zero,sup_bot_eq,Fin.cons_zero]
    | succ j =>
      rw [Fin.val_succ,cons_prefix _ _ j.isLt.le,← sup_assoc,Fin.cons_succ]
      exact h j

theorem aug_sup : aug I a ⊔ J = aug (I ⊔ J) a := sup_right_comm _ _ _

theorem adjust_aug (ht : t ∈ J) : aug J (a+t) = aug J a := by
  refine le_antisymm (sup_le le_aug ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
    (sup_le le_aug ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
  · exact (aug J a).add_mem in_aug (le_aug ht)
  · simpa only [add_sub_cancel_right] using (aug J (a+t)).sub_mem in_aug (le_aug ht)

end BUFM.Geometry.FlatCut

end
end


-- Positive.RestoreFirst
section


/-! # Restoring the first equation after modifying it by later equations -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


theorem regular_subtract (ht : t ∈ I) (hr : RegularMod I (a+t)) : RegularMod I a := by
  intro b hb
  refine hr (mem_colon.mpr ?_)
  rw [mul_add]
  exact I.add_mem (mem_colon.mp hb) (I.mul_mem_left b ht)

theorem restore [IsLocalRing A] [IsNoetherianRing A] (ht : t ∈ I ⊔ equations y)
    (hp : aug I (a+t) ⊔ equations y ≠ ⊤) (ha : RegularMod I (a+t))
    (hs : InOrder (aug I (a+t)) y) : RegularMod I a := by
  induction n generalizing I with
  | zero =>
    rw [← last,zero,sup_bot_eq] at ht
    exact regular_subtract ht ha
  | succ n ih =>
    cases y using Fin.consCases with
    | h b y =>
      rw [total_cons] at ht hp
      have hm := le_maximalIdeal hp
      obtain ⟨hb,hr⟩ := cons_in_order.mp hs
      have ha' : a+t ∈ maximalIdeal A := hm ((show aug (aug I (a+t)) b ≤ _ from le_sup_left)
        (le_aug in_aug))
      have hb' : b ∈ maximalIdeal A := hm ((show aug (aug I (a+t)) b ≤ _ from le_sup_left) in_aug)
      rw [switch] at hp hr
      exact first_after_swap (first_after_swap ha hb ha')
        (ih ht hp (second_after_swap ha hb) hr) hb'

end BUFM.Geometry.FlatCut

end
end


-- Positive.OrderedFromLocalDepth
section


/-! # A list is regular if its length is a common depth bound along its zero locus -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


theorem ordered [IsLocalRing A] [IsNoetherianRing A] (hp : I ⊔ equations y ≠ ⊤)
    (h : LocalLength I (I ⊔ equations y) n) : InOrder I y := by
  induction n generalizing I with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    cases y using Fin.consCases with
    | h a y =>
      rw [total_cons,aug_sup] at hp h
      obtain ⟨t,ht,hr⟩ := h.perturb
      have hp' : aug I (a+t) ⊔ equations y ≠ ⊤ := by rwa [aug_sup,adjust_aug ht]
      have he : a+t ∈ aug (I ⊔ equations y) a :=
        (aug _ _).add_mem in_aug (le_aug ht)
      have h' := h.drop hr he
      have hu : InOrder (aug I (a+t)) y :=
        ih hp' (by rwa [aug_sup,adjust_aug ht])
      have ha := restore ht hp' hr hu
      refine cons_in_order.mpr ⟨ha,ih ?_ ?_⟩
      · rwa [aug_sup]
      · rw [aug_sup]
        exact h.drop ha in_aug

theorem sequence_of_local_depth [IsLocalRing A] [IsNoetherianRing A]
    (hp : equations y ≠ ⊤)
    (h : ∀ (P : Ideal A) [P.IsPrime], equations y ≤ P → Deep (Localization.AtPrime P) n) :
    Sequence y := by
  have he : LocalLength (⊥ : Ideal A) (⊥ ⊔ equations y) n := by
    intro P hP hle
    rw [Ideal.map_bot,length_iff_depth]
    exact h P (le_trans le_sup_right hle)
  have ho := ordered (I:=⊥) (y:=y) (by simpa only [bot_sup_eq] using hp) he
  apply (criterion y).mpr
  simpa only [InOrder,bot_sup_eq,and_iff_right hp] using ho

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularLengthLift
section


/-! # Lifting the recursive depth bound from the quotient by the starting ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


theorem RegularLength.lift_map (hs : Function.Surjective f) (hk : RingHom.ker f ≤ I)
    (h : RegularLength (Ideal.map f I) n) : RegularLength I n := by
  induction n generalizing I with
  | zero =>
    intro he
    exact h.proper (by rw [he,Ideal.map_top])
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨a,rfl⟩ := hs b
    rw [regular_quotient hs,sup_eq_left.mpr hk] at hb
    refine ⟨a,hb,ih (hk.trans le_aug) ?_⟩
    rwa [aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton]

theorem lift_depth (h : Deep (A ⧸ I) n) : RegularLength I n := by
  refine RegularLength.lift_map (Ideal.Quotient.mk_surjective (I:=I)) (le_of_eq Ideal.mk_ker) ?_
  rwa [Ideal.map_quotient_self,length_iff_depth]

end BUFM.Geometry.FlatCut

end
end


-- Positive.PrimeParameterDomain
section



/-! # A prime parameter outside the minimal primes forces the local ring to be a domain -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


omit [IsNoetherianRing A] in
theorem domain_of_bot (hp : (⊥ : Ideal A).IsPrime) : IsDomain A := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr
  exact ⟨⟨fun {x y} h ↦ (hp.mem_or_mem (Ideal.mem_bot.mpr h)).imp
    Ideal.mem_bot.mp Ideal.mem_bot.mp⟩,inferInstance⟩

theorem prime_parameter (ha : a ∈ maximalIdeal A)
    (hm : ∀ P ∈ (⊥ : Ideal A).minimalPrimes, a ∉ P) (hd : IsDomain (A ⧸ Ideal.span {a})) :
    IsDomain A := by
  haveI := (Ideal.Quotient.isDomain_iff_prime _).mp hd
  obtain ⟨P,hP,h⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ Ideal.span {a})
  have hp := hP.1.1
  have he : P = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
      (IsNoetherian.noetherian _) _ (maximalIdeal_le_jacobson _)
    intro t ht
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp (h ht)
    exact Submodule.smul_mem_smul ha ((hp.mem_or_mem ht).resolve_left (hm _ hP))
  exact domain_of_bot (he ▸ hp)

end BUFM.Geometry.FlatCut

end
end


-- Positive.ParameterOffMinimal
section


/-! # Choosing a parameter outside the minimal primes without changing the other generators -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


omit [IsNoetherianRing A] [IsLocalRing A] in
theorem empty_equations (y : Fin 0 → A) : equations y = ⊥ := by rw [← last,zero]

theorem parameter (H : DimensionTheorems.{u}) (hd : ringKrullDim A = ↑(n+1))
    (hy : maximalIdeal A = aug (equations y) a) :
    ∃ b : A, maximalIdeal A = aug (equations y) b ∧
      ∀ P ∈ (⊥ : Ideal A).minimalPrimes, b ∉ P := by
  let hf := Ideal.finite_minimalPrimes_of_isNoetherianRing A (⊥ : Ideal A)
  have hv : ∀ P ∈ hf.toFinset, P.IsPrime ∧ ¬ aug (equations y) a ≤ P := by
    intro P hp
    have hp' := hf.mem_toFinset.mp hp
    haveI := hp'.1.1
    refine ⟨hp'.1.1,fun h ↦ ?_⟩
    rw [← hy] at h
    have hc := H.krull (Fin.elim0 : Fin 0 → A) P (by rwa [empty_equations])
    rw [localization_max _ h,hd,Nat.cast_le] at hc
    omega
  obtain ⟨t,ht,he⟩ := avoid_coset hv
  exact ⟨a+t,by rwa [adjust_aug ht],fun P hp ↦ he P (hf.mem_toFinset.mpr hp)⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.ParameterMaximal
section


/-! # Maximal generators of the quotient by a parameter -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


omit [IsNoetherianRing A] in
theorem generators_quotient [IsLocalRing B] (hs : Function.Surjective f)
    (he : f a = 0) (hy : maximalIdeal A = aug (equations y) a) :
    maximalIdeal B = equations (f ∘ y) := by
  have hm := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hs (K:=maximalIdeal B))
  have hv : Ideal.map f (maximalIdeal A) = maximalIdeal B := by
    rw [← hm,Ideal.map_comap_of_surjective f hs]
  rw [← hv,hy,aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton,he,Ideal.span_singleton_eq_bot.mpr rfl,
    sup_bot_eq,equations,equations,Ideal.map_span,Set.range_comp]

theorem bound_by_generators (H : DimensionTheorems.{u}) (hy : maximalIdeal A = equations y) :
    ringKrullDim A ≤ n := by
  have hm : maximalIdeal A ∈ (equations y).minimalPrimes := by
    rw [← hy]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have hb := H.krull y _ hm
  rwa [localization_max _ le_rfl] at hb

end BUFM.Geometry.FlatCut

end
end


-- Positive.ParameterDimension
section


/-! # The lower dimension inequality for a cut by one element -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


theorem parameter_dimension (H : DimensionTheorems.{u})
    (hd : ringKrullDim A = ↑(n+1)) (ha : a ∈ maximalIdeal A)
    (hu : ringKrullDim (A ⧸ Ideal.span {a}) ≤ n) :
    ringKrullDim (A ⧸ Ideal.span {a}) = n := by
  let z := fun _ : Fin 1 ↦ a
  have hz : equations z = Ideal.span {a} := by rw [equations,Set.range_const]
  rw [← hz] at hu ⊢
  have hp : equations z ≠ ⊤ := by
    rw [hz]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  haveI := Ideal.Quotient.nontrivial hp
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (equations z)) Ideal.Quotient.mk_surjective
  obtain ⟨d,he⟩ := finite_dimension (R:=A ⧸ equations z) H
  obtain ⟨w,hw⟩ := lift hp he
  have hh := H.krull w _ hw
  rw [localization_max _ le_rfl,hd,Nat.cast_le] at hh
  exact le_antisymm hu (by rw [he,Nat.cast_le]; omega)

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularParameterStep
section


/-! # A regular local ring of positive dimension has a regular quotient of dimension one less -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


theorem regular_parameter (H : DimensionTheorems.{u}) (hd : ringKrullDim A = ↑(n+1))
    (hy : maximalIdeal A = aug (equations y) a) :
    ∃ b : A, b ∈ maximalIdeal A ∧ (∀ P ∈ (⊥ : Ideal A).minimalPrimes, b ∉ P) ∧
      ringKrullDim (A ⧸ Ideal.span {b}) = n ∧
      ∃ _ : IsLocalRing (A ⧸ Ideal.span {b}), ∃ w : Fin n → (A ⧸ Ideal.span {b}),
        maximalIdeal _ = equations w := by
  obtain ⟨b,hb,hm⟩ := parameter H hd hy
  have hh : b ∈ maximalIdeal A := by rw [hb]; exact in_aug
  have hn : Ideal.span {b} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hh)
  let q := Ideal.Quotient.mk (Ideal.span {b})
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := Ideal.Quotient.nontrivial hn
  haveI := IsLocalRing.of_surjective' q hs
  have he : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hg := generators_quotient hs he hb
  exact ⟨b,hh,hm,parameter_dimension H hd hh (bound_by_generators H hg),inferInstance,_,hg⟩

omit [IsNoetherianRing A] in
theorem initial_regular (ha : ∀ P ∈ (⊥ : Ideal A).minimalPrimes, a ∉ P)
    (h : IsDomain A) : RegularMod (⊥ : Ideal A) a := by
  have hn : a ≠ 0 := by
    obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ maximalIdeal A)
    exact fun he ↦ ha P hP (he.symm ▸ P.zero_mem)
  intro t ht
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp ht))).resolve_right hn)

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularDomainDepth
section


/-! # Regular local rings are domains of depth equal to their dimension -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset

open Parameters Parameters.Punctured
variable [IsLocalRing A] [IsNoetherianRing A]
           {d : ℕ}


theorem regular_domain_depth (H : DimensionTheorems.{u}) (hd : ringKrullDim A = n)
    (hy : maximalIdeal A = equations y) : IsDomain A ∧ Deep A n := by
  induction n generalizing A with
  | zero =>
    rw [empty_equations] at hy
    have hm : (⊥ : Ideal A).IsPrime := by rw [← hy]; infer_instance
    exact ⟨domain_of_bot hm,length_iff_depth.mp hm.ne_top⟩
  | succ n ih =>
    cases y using Fin.consCases with
    | h a y =>
      rw [equations_cons,sup_comm] at hy
      obtain ⟨b,hb,hm,hd',hl,w,hw⟩ := regular_parameter H hd (a:=a) (y:=y) hy
      haveI := hl
      obtain ⟨h₁,h₂⟩ := ih hd' hw
      have h := prime_parameter hb hm h₁
      refine ⟨h,length_iff_depth.mp ⟨b,initial_regular hm h,?_⟩⟩
      rw [aug,bot_sup_eq]
      exact lift_depth h₂

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem regular_deep (H : DimensionTheorems.{u}) (h : RegularLocal A)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim A) : Deep A n := by
  obtain ⟨h₁,h₂,d,hd,y,hy⟩ := h
  haveI := h₁
  haveI := h₂
  rw [hd,Nat.cast_le] at hn
  obtain ⟨k,hk,z,hz⟩ := (regular_domain_depth H hd hy).2
  exact ⟨k,hn.trans hk,z,hz⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.IndependenceAndRankByMinorsAtTheGenericAndClosedPoints
section




/-! # Rank and independence under generalization by determinantal tests -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
theorem matrix_rank_difference {X N : Matrix ι ι k} [Fact p.Prime] [CharP k p]
    (hc : Commute X N) (hn : N ^ (p ^ h) = 0)
    (hi : LinearIndependent k (fun i : Fin r ↦ (X ^ (p^h)) ^ i.val * N ^ a)) :
    r + (N ^ (a+1)).rank ≤ (N ^ a).rank := by
  let e : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have H := hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  change LinearIndependent k (fun i : Fin r ↦ e ((X ^ (p^h)) ^ i.val * N ^ a)) at H
  simp only [map_mul,map_pow] at H
  have he : e N ^ (p ^ h) = 0 := by rw [← map_pow,hn,map_zero]
  have ht := rank_difference_of_independent (hc.map e) he H
  rw [← map_pow,← map_pow] at ht
  exact ht

open BUFM.PositiveBG.Crystalline.Inertia

theorem independent_iff_minor (M : Matrix ι (Fin r) k) :
    LinearIndependent k M.col ↔ ∃ f, (M.submatrix f id).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨D,hd⟩ := column_retraction M h
    exact minor_of_split M D hd
  · rintro ⟨f,hf⟩
    rw [← Matrix.mulVec_injective_iff]
    intro u v h
    apply Matrix.mulVec_injective_of_isUnit ((M.submatrix f id).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr hf))
    funext i
    exact congrFun h (f i)
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
theorem rank_at_least_iff_minor {τ : Type w} [Fintype τ] (M : Matrix ι τ k) :
    r ≤ M.rank ↔ ∃ i : Fin r → ι, ∃ j : Fin r → τ, (M.submatrix i j).det ≠ 0 := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  constructor
  · intro h
    obtain ⟨κ,b,hb,hspan,hi⟩ := exists_linearIndependent' k M.col
    letI : Fintype κ := Fintype.ofInjective b hb
    rw [← hspan,finrank_span_eq_card hi] at h
    let e : Fin r → κ := fun i ↦ (Fintype.equivFin κ).symm (i.castLE h)
    have he : Function.Injective e := by
      intro i j hh
      exact Fin.ext (congrArg (@Fin.val (Fintype.card κ)) ((Fintype.equivFin κ).symm.injective hh))
    have hs : LinearIndependent k (M.submatrix id (b ∘ e)).col := hi.comp e he
    obtain ⟨i,di⟩ := (independent_iff_minor _).mp hs
    exact ⟨i,b ∘ e,di⟩
  · rintro ⟨i,j,d⟩
    have hi : LinearIndependent k (M.col ∘ j) :=
      (independent_iff_minor (M.submatrix id j)).mpr ⟨i,d⟩
    have hs := Submodule.finrank_mono (Submodule.span_mono (R := k)
      (Set.range_comp_subset_range j M.col))
    rwa [finrank_span_eq_card hi,Fintype.card_fin] at hs

theorem zero_minors_iff_rank {τ : Type w} [Fintype τ] (M : Matrix ι τ k) :
    (∀ i : Fin r → ι, ∀ j : Fin r → τ, (M.submatrix i j).det = 0) ↔ M.rank < r := by
  rw [← not_le,rank_at_least_iff_minor]
  simp
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
variable {L : Type z} [Field L]
theorem minors_at_field_point (M : Matrix ι ι A) (f : A →+* k) :
    (∀ i j : Fin r → ι, (M.submatrix i j).det ∈ RingHom.ker f) ↔
      (f.mapMatrix M).rank < r := by
  rw [← zero_minors_iff_rank]
  simp only [RingHom.mem_ker,RingHom.map_det]
  rfl

theorem rank_at_specialization (M : Matrix ι ι A) {f : A →+* k} {g : A →+* L}
    (hs : RingHom.ker f ≤ RingHom.ker g) :
    (g.mapMatrix M).rank ≤ (f.mapMatrix M).rank := by
  by_contra! hh
  have h₀ := (minors_at_field_point M f).mpr hh
  have h₁ : (g.mapMatrix M).rank < (g.mapMatrix M).rank :=
    (minors_at_field_point M g).mp (fun i j ↦ hs (h₀ i j))
  exact (lt_irrefl _ h₁)

theorem independent_at_generalization (M : Matrix ι (Fin r) A)
    {f : A →+* k} {g : A →+* L} (hs : RingHom.ker f ≤ RingHom.ker g)
    (hi : LinearIndependent L (M.map g).col) :
    LinearIndependent k (M.map f).col := by
  obtain ⟨i,di⟩ := (independent_iff_minor _).mp hi
  refine (independent_iff_minor _).mpr ⟨i,fun h ↦ di ?_⟩
  change (g.mapMatrix (M.submatrix i id)).det = 0
  rw [← RingHom.map_det]
  apply hs
  rw [RingHom.mem_ker,RingHom.map_det]
  exact h
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.ThePowersOfTheCommutingMatrixDetermineEveryRankDifference
section


/-! # Detection of the dimensions of all the images at a single point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
variable {L : Type z} [Field L]
def powersTable (X N : Matrix ι ι A) (Q a r : ℕ) : Matrix (ι × ι) (Fin r) A :=
  Matrix.of fun ij l ↦ ((X ^ Q)^l.val * N ^ a) ij.1 ij.2

theorem powersTable_map (X N : Matrix ι ι A) (Q a r : ℕ) (f : A →+* k) :
    (powersTable X N Q a r).map f =
      powersTable (f.mapMatrix X) (f.mapMatrix N) Q a r := by
  ext ⟨i,j⟩ l
  change f.mapMatrix ((X ^ Q)^l.val * N ^ a) i j =
    ((f.mapMatrix X ^ Q)^l.val * f.mapMatrix N ^ a) i j
  rw [map_mul,map_pow,map_pow,map_pow]

theorem independent_powersTable (X N : Matrix ι ι k) (Q a r : ℕ) :
    LinearIndependent k (powersTable X N Q a r).col ↔
    LinearIndependent k (fun i : Fin r ↦ (X ^ Q)^i.val * N ^ a) := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  have he : ∀ b : Fin r → k, (∑ i, b i • (powersTable X N Q a r).col i = 0) ↔
      ∑ i, b i • ((X ^ Q)^i.val * N ^ a) = 0 := by
    intro b
    constructor
    · intro h
      ext i j
      have hw := congrFun h (i,j)
      simp only [Finset.sum_apply] at hw
      rw [Matrix.sum_apply]
      exact hw
    · intro h
      funext ⟨i,j⟩
      have hw := congrArg (fun M : Matrix ι ι k ↦ M i j) h
      dsimp only at hw
      rw [Matrix.sum_apply] at hw
      simp only [Finset.sum_apply]
      exact hw
  simp only [he]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
variable {L : Type z} [Field L]
/-- The powers acting on each image realize the entire rank drop. -/
def Detects (Q : ℕ) (X N : Matrix ι ι k) : Prop :=
  ∀ a : ℕ, LinearIndependent k (fun i : Fin ((N^a).rank - (N^(a+1)).rank) ↦
    (X ^ Q)^i.val * N ^ a)

theorem ranks_of_detection {X N : Matrix ι ι A} {f : A →+* k} {g : A →+* L}
    [Fact p.Prime] [CharP k p] (hs : RingHom.ker f ≤ RingHom.ker g)
    (hc : Commute (f.mapMatrix X) (f.mapMatrix N))
    (hn : f.mapMatrix N ^ (p ^ h) = 0)
    (hd : Detects (p ^ h) (g.mapMatrix X) (g.mapMatrix N)) (a : ℕ) :
    (f.mapMatrix N ^ a).rank = (g.mapMatrix N ^ a).rank := by
  induction a with
  | zero => simp
  | succ a ih =>
    let s := (g.mapMatrix N ^ a).rank - (g.mapMatrix N ^ (a+1)).rank
    have hi : LinearIndependent L ((powersTable X N (p^h) a s).map g).col := by
      rw [powersTable_map,independent_powersTable]
      exact hd a
    have hf := independent_at_generalization _ hs hi
    rw [powersTable_map,independent_powersTable] at hf
    have ht := matrix_rank_difference hc hn hf
    have hl := rank_at_specialization (N ^ (a+1)) hs
    rw [map_pow,map_pow] at hl
    rw [ih] at ht
    dsimp only [s] at ht
    omega
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.SpecializationAtAPointDetectingTheJordanPartition
section



/-! # A prime below a detecting point has its Jordan partition -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module
universe u v w z
set_option maxHeartbeats 3400000
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] [DecidableEq ι]
    {A : Type w} [CommRing A] {p h a r : ℕ}
variable {L : Type z} [Field L]
theorem pattern_iff_ranks (N : Matrix ι ι A) (f : A →+* k)
    (d : Nat.Partition (Fintype.card ι)) :
    Pattern (RingHom.ker f) N d ↔ ∀ a, (f.mapMatrix N ^ a).rank = jordanRank d a := by
  unfold Pattern
  simp only [minors_at_field_point,map_pow]
  constructor
  · intro he a
    exact le_antisymm (Nat.lt_succ_iff.mp ((he a _).mpr (Nat.lt_succ_self _)))
      (Nat.lt_succ_iff.mp ((he a _).mp (Nat.lt_succ_self _)))
  · intro he a r
    rw [he]

theorem pattern_of_detection {X N : Matrix ι ι A} {f : A →+* k} {g : A →+* L}
    [Fact p.Prime] [CharP k p] (hs : RingHom.ker f ≤ RingHom.ker g)
    (hc : Commute (f.mapMatrix X) (f.mapMatrix N))
    (hn : f.mapMatrix N ^ (p ^ h) = 0)
    (hd : Detects (p ^ h) (g.mapMatrix X) (g.mapMatrix N))
    (d : Nat.Partition (Fintype.card ι)) (hw : Pattern (RingHom.ker g) N d) :
    Pattern (RingHom.ker f) N d := by
  rw [pattern_iff_ranks] at hw ⊢
  exact fun a ↦ (ranks_of_detection hs hc hn hd a).trans (hw a)
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.LiftingAResidualCyclicVectorOverAReducedLocalRing
section


/-! # Lifting a cyclic vector over a reduced local ring -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
def cyclicMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (A ^ j.val *ᵥ x) i

def shift (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

theorem cyclic_shift [IsReduced R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hn : IsNilpotent A) (x : Fin n → R) :
    A * cyclicMatrix A x = cyclicMatrix A x * shift R n := by
  ext i j
  have he : (A * cyclicMatrix A x) i j = (A^(j.val+1) *ᵥ x) i := by
    rw [pow_succ',← Matrix.mulVec_mulVec]
    rfl
  rw [he,Matrix.mul_apply]
  by_cases h : j.val + 1 < n
  · let k : Fin n := ⟨j.val+1,h⟩
    rw [Finset.sum_eq_single k]
    · simp [cyclicMatrix,shift,k]
    · intro a _ hak
      have hne : a.val ≠ j.val+1 := fun e ↦ hak (Fin.ext e)
      simp [shift,hne]
    · simp
  · have hzero := nil_power hn
    rw [Fintype.card_fin] at hzero
    rw [show j.val+1 = n by omega,hzero,Matrix.zero_mulVec,Pi.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val ≠ j.val+1 := by omega
    simp [shift,hk]

theorem map_cyclic {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    f.mapMatrix (cyclicMatrix A x) = cyclicMatrix (f.mapMatrix A) (f ∘ x) := by
  ext i j
  simp only [cyclicMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,Matrix.of_apply]
  rw [show (A.map ⇑f)^j.val = (A^j.val).map ⇑f from (map_pow (f.mapMatrix) A j.val).symm]
  simp [Matrix.mulVec,dotProduct, map_sum]

theorem cyclic_unit [IsLocalRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (hc : (cyclicMatrix ((residue R).mapMatrix A) (residue R ∘ x)).det ≠ 0) :
    IsUnit (cyclicMatrix A x).det := by
  rw [← residue_ne_zero_iff_isUnit,RingHom.map_det,map_cyclic]
  exact hc
end BUFM.TameGeometry.Cyclic

end
end
