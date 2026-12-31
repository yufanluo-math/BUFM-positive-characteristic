import CoreBatch00329
import CoreBatch00330
import CoreBatch00327
import CoreBatch00337
import BUFM.NormalTransfer
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import BUFM.LocalAlphabet


-- Positive.RegularFacts
section




/-! # The remaining regularity and normality results after depth and dimension drop -/
noncomputable section
namespace BUFM.Geometry
open Conormal IsLocalRing
universe u
set_option maxHeartbeats 1200000

structure RegularFacts.{v} : Prop where
  /-- Localization of a regular local ring. -/
  reg : ∀ {A : Type v} [CommRing A], RegularLocal A →
    ∀ (Q : Ideal A) [Q.IsPrime], RegularLocal (Localization.AtPrime Q)
  /-- Cohen--Macaulay criterion for a regular sequence (Matsumura,
  Commutative Ring Theory, Cambridge, Chapters 6 and 7)
  in the height formulation, only for regular local rings. -/
  cut : ∀ {A : Type v} [CommRing A] {b : ℕ} (y : Fin b → A),
    RegularLocal A → equations y ≠ ⊤ →
    (∀ Q : Ideal A, ∀ [Q.IsPrime], equations y ≤ Q →
      (b : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q)) → Sequence y
  /-- Serre's criterion (Matsumura, Chapter 6) in the equivalent local form.
  At each prime of the quotient, either the local ring is normal or
  it has depth at least two. -/
  serre : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A),
    J ≠ ⊤ → (∀ Q : Ideal A, ∀ [Q.IsPrime], J ≤ Q →
      NormalLocal (layer J Q) ∨ Deep (layer J Q) 2) → NormalLocal (A ⧸ J)

theorem RegularFacts.results (h : RegularFacts.{u}) (H : Parameters.DimensionTheorems.{u}) :
    RegularResults.{u} :=
  ⟨h.reg,h.cut,FlatCut.depth,fun _ hs ↦ FlatCut.dimension H hs,h.serre⟩

end BUFM.Geometry

end
end


-- Positive.CutInRegularRing
section



/-! # Height criterion for a specified ordered sequence in a regular local ring -/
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


open Parameters

def LocalizationRegular.{w} :=
  ∀ {R : Type w} [CommRing R], RegularLocal R →
    ∀ (Q : Ideal R) [Q.IsPrime], RegularLocal (Localization.AtPrime Q)

theorem depth_bound (H : DimensionTheorems.{u}) (hr : RegularLocal A) :
    Deep A n ↔ (n : WithBot ℕ∞) ≤ ringKrullDim A := by
  refine ⟨?_,regular_deep H hr⟩
  rintro ⟨k,hk,z,hz⟩
  haveI := hr.1
  obtain ⟨hl,_⟩ := hr.2
  haveI := hl
  obtain ⟨d,_,he⟩ := dimension H hz
  rw [he,Nat.cast_le]
  omega

theorem regular_cut (H : DimensionTheorems.{u}) (reg : LocalizationRegular.{u})
    (hr : RegularLocal A) (hp : equations y ≠ ⊤)
    (h : ∀ (Q : Ideal A) [Q.IsPrime], equations y ≤ Q →
      (n : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q)) : Sequence y := by
  haveI := hr.1
  obtain ⟨hl,_⟩ := hr.2
  haveI := hl
  exact sequence_of_local_depth hp (fun Q _ hQ ↦ regular_deep H (reg hr Q) (h Q hQ))

end BUFM.Geometry.FlatCut

end
end


-- Positive.NormalOrTwo
section



/-! # A local normality test with depth at the remaining primes -/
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

open IsLocalization
variable {Q U V : Ideal A}


def NormalOrTwo (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime], NormalLocal (Localization.AtPrime P) ∨ Deep (Localization.AtPrime P) 2

theorem exists_associated [IsNoetherianRing A] (h : I ≠ ⊤) : (associated I).Nonempty := by
  by_contra hn
  have hr : RegularMod I 0 := regular_of_avoids (fun P hp ↦ (hn ⟨P,hp⟩).elim)
  exact (Ideal.ne_top_iff_one _).mp h (hr (mem_colon.mpr (by simp)))

theorem associated_le (hp : P ∈ associated I) : I ≤ P := by
  obtain ⟨_,_,_,rfl⟩ := hp
  exact le_colon

theorem nonzero_at_annihilator [P.IsPrime] (he : colon ⊥ a = P) : localMap P a ≠ 0 := by
  intro hz
  have ht : localMap P a ∈ Ideal.map (localMap P) ⊥ := by rw [hz]; exact zero_mem _
  rw [show localMap P a = mk' (Localization.AtPrime P) a (1:P.primeCompl)
    from (mk'_one _ _).symm,mk'_mem_map_algebraMap_iff] at ht
  obtain ⟨d,hd,hd'⟩ := ht
  exact hd (show d ∈ P from he ▸ mem_colon.mpr hd')

theorem NormalOrTwo.normal_at [P.IsPrime] (h : NormalOrTwo A) (hp : P ∈ associated ⊥) :
    NormalLocal (Localization.AtPrime P) := by
  refine (h P).resolve_right fun hd ↦ associated_at_prime (n:=1) hp ?_
  rwa [Ideal.map_bot,length_iff_depth]

end BUFM.Geometry.FlatCut

end
end


-- Positive.AssociatedInColon
section


/-! # Detecting a nonzero class by a prime annihilator of a multiple -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem compose_colon : colon (colon I a) t = colon I (t*a) := by
  ext x
  rw [mem_colon,mem_colon,mem_colon,mul_assoc]

theorem associated_of_not_mem [IsNoetherianRing A] (h : a ∉ I) :
    ∃ P ∈ associated I, colon I a ≤ P := by
  obtain ⟨P,hP⟩ := exists_associated (colon_ne h)
  refine ⟨P,?_,associated_le hP⟩
  obtain ⟨hp,t,ht,he⟩ := hP
  exact ⟨hp,t*a,mt mem_colon.mpr ht,compose_colon.symm.trans he⟩

theorem NormalOrTwo.square_zero [IsNoetherianRing A] (h : NormalOrTwo A)
    (ha : a*a = 0) : a = 0 := by
  by_contra hn
  obtain ⟨P,hP,hle⟩ := associated_of_not_mem (mt Ideal.mem_bot.mp hn)
  haveI := hP.1
  haveI := (h.normal_at hP).2.1
  have hz : localMap P a = 0 := by
    have hh : localMap P a * localMap P a = 0 := by rw [← map_mul,ha,map_zero]
    exact (mul_eq_zero.mp hh).elim id id
  have ht : localMap P a ∈ Ideal.map (localMap P) ⊥ := by rw [hz]; exact zero_mem _
  rw [show localMap P a = mk' (Localization.AtPrime P) a (1:P.primeCompl)
    from (mk'_one _ _).symm,mk'_mem_map_algebraMap_iff] at ht
  obtain ⟨d,hd,hd'⟩ := ht
  exact hd (hle (mem_colon.mpr hd'))

end BUFM.Geometry.FlatCut

end
end


-- Positive.LocalizedIntersection
section


/-! # Localization commutes with intersection and annihilators of principal ideals -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem map_inf [P.IsPrime] :
    Ideal.map (localMap P) (I ⊓ J) =
      Ideal.map (localMap P) I ⊓ Ideal.map (localMap P) J := by
  apply le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
  intro x hx
  obtain ⟨a,s,rfl⟩ := mk'_surjective P.primeCompl x
  rw [Submodule.mem_inf,mk'_mem_map_algebraMap_iff,mk'_mem_map_algebraMap_iff] at hx
  obtain ⟨⟨b,hb,hb'⟩,c,hc,hc'⟩ := hx
  rw [mk'_mem_map_algebraMap_iff]
  refine ⟨b*c,P.primeCompl.mul_mem hb hc,?_,?_⟩
  · rw [mul_comm b c,mul_assoc]
    exact I.mul_mem_left c hb'
  · rw [mul_assoc]
    exact J.mul_mem_left b hc'

theorem map_single_colon [P.IsPrime] : Ideal.map (localMap P) (colon I s) =
    colon (Ideal.map (localMap P) I) (localMap P s) := by
  ext x
  obtain ⟨a,r,rfl⟩ := mk'_surjective P.primeCompl x
  rw [mem_colon,show localMap P s = mk' (Localization.AtPrime P) s (1:P.primeCompl)
    from (mk'_one _ _).symm,← mk'_mul,mk'_mem_map_algebraMap_iff,mk'_mem_map_algebraMap_iff]
  simp only [mem_colon,mul_assoc]

end BUFM.Geometry.FlatCut

end
end


-- Positive.LocalizedAnnihilator
section


/-! # Annihilators of finitely generated ideals commute with localization -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem annihilator_single (s : A) :
    (Ideal.span {s}).annihilator = colon ⊥ s := by
  ext x
  rw [Submodule.mem_annihilator,mem_colon,Ideal.mem_bot]
  constructor
  · exact fun h ↦ h s (Ideal.subset_span (Set.mem_singleton _))
  · intro h b hb
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [smul_eq_mul,← mul_assoc,h,zero_mul]

theorem annihilator_join (I J : Ideal A) :
    (I ⊔ J).annihilator = I.annihilator ⊓ J.annihilator := by
  ext x
  rw [Submodule.mem_inf,Submodule.mem_annihilator,Submodule.mem_annihilator,Submodule.mem_annihilator]
  constructor
  · exact fun h ↦ ⟨fun a ha ↦ h _ ((show I ≤ I ⊔ J from le_sup_left) ha),
      fun a ha ↦ h _ ((show J ≤ I ⊔ J from le_sup_right) ha)⟩
  · rintro ⟨h₁,h₂⟩ t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
    rw [smul_add,h₁ a ha,h₂ b hb,add_zero]

theorem map_annihilator [IsNoetherianRing A] [P.IsPrime] :
    Ideal.map (localMap P) I.annihilator = (Ideal.map (localMap P) I).annihilator := by
  refine Submodule.fg_induction A A
    (fun I ↦ Ideal.map (localMap P) I.annihilator = (Ideal.map (localMap P) I).annihilator)
    ?_ ?_ I (IsNoetherian.noetherian _)
  · intro s
    change Ideal.map _ (Ideal.span {s}).annihilator = (Ideal.map _ (Ideal.span {s})).annihilator
    rw [Ideal.map_span,Set.image_singleton,annihilator_single,annihilator_single,
      map_single_colon,Ideal.map_bot]
  · intro U V hu hv
    rw [annihilator_join,map_inf,hu,hv,Ideal.map_sup,annihilator_join]

end BUFM.Geometry.FlatCut

end
end


-- Positive.SaturatedPieces
section


/-! # The two annihilator ideals are saturated with respect to regular elements -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem regular_annihilator (h : RegularMod (⊥ : Ideal A) a) :
    RegularMod I.annihilator a := by
  intro t ht
  rw [mem_colon,Submodule.mem_annihilator] at ht
  rw [Submodule.mem_annihilator]
  intro b hb
  exact Ideal.mem_bot.mp (h (mem_colon.mpr (by
    rw [smul_eq_mul,mul_right_comm,Ideal.mem_bot];exact ht b hb)))

theorem regular_single_colon (h : RegularMod (⊥ : Ideal A) a) :
    RegularMod (colon ⊥ s) a := by
  rw [← annihilator_single]
  exact regular_annihilator h

theorem NormalOrTwo.trivial_inf [IsNoetherianRing A] (h : NormalOrTwo A) (I : Ideal A) :
    I ⊓ I.annihilator = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  exact Ideal.mem_bot.mpr (h.square_zero (Submodule.mem_annihilator.mp ha.2 a ha.1))

theorem annihilator_ne_top (h : I ≠ ⊥) : I.annihilator ≠ ⊤ := by
  intro he
  apply h
  apply le_bot_iff.mp
  intro a ha
  have hm : (1:A) ∈ I.annihilator := (Ideal.eq_top_iff_one _).mp he
  simpa only [Ideal.mem_bot,one_smul] using Submodule.mem_annihilator.mp hm a ha

end BUFM.Geometry.FlatCut

end
end


-- Positive.SplitSocle
section


/-! # Splitting a putative socle element over disjoint saturated ideals -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem split_unique (hd : I ⊓ J = ⊥) (ha : a ∈ I) (hb : b ∈ J)
    (hs : s ∈ I) (ht : t ∈ J) (he : a+b = s+t) : a = s := by
  have hm : a-s ∈ I ⊓ J := by
    refine ⟨I.sub_mem ha hs,?_⟩
    rw [show a-s=t-b by linear_combination he]
    exact J.sub_mem ht hb
  rwa [hd,Ideal.mem_bot,sub_eq_zero] at hm

theorem split_socle (hd : I ⊓ J = ⊥) (hb : RegularMod (aug ⊥ a) b) (hi : RegularMod I a) (hj : RegularMod J a)
    (hx : t*a ∈ I ⊔ J) (hy : t*b ∈ I ⊔ J) : t ∈ I ⊔ J := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,z,hz,hf⟩ := Submodule.mem_sup.mp hy
  have hu' := split_unique hd (I.mul_mem_right b hu) (J.mul_mem_right b hv)
    (I.mul_mem_right a hw) (J.mul_mem_right a hz) (by
      rw [← add_mul,he,← add_mul,hf,mul_right_comm])
  have hc : u ∈ aug ⊥ a := hb (mem_colon.mpr (mem_aug.mpr ⟨w,by
    rw [Ideal.mem_bot,sub_eq_zero,hu',mul_comm]⟩))
  obtain ⟨c,hc⟩ := mem_aug.mp hc
  rw [Ideal.mem_bot,sub_eq_zero] at hc
  have h₁ := hi (mem_colon.mpr (show c*a ∈ I from by rwa [mul_comm,← hc]))
  have h₂ := hj (mem_colon.mpr (show (t-c)*a ∈ J from by
    rwa [sub_mul,← he,mul_comm c,← hc,add_sub_cancel_left]))
  exact Submodule.mem_sup.mpr ⟨_,h₁,_,h₂,add_sub_cancel _ _⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.SocleAtAssociated
section


/-! # Detecting an associated prime by the socle at that prime -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem associated_local [P.IsPrime] (hp : P ∈ associated I) :
    maximalIdeal (Localization.AtPrime P) ∈ associated (Ideal.map (localMap P) I) := by
  obtain ⟨_,t,_,he⟩ := hp
  have he' : colon (Ideal.map (localMap P) I) (localMap P t) = maximalIdeal _ := by
    rw [← map_single_colon,he]
    exact Localization.AtPrime.map_eq_maximalIdeal
  refine ⟨inferInstance,_,?_,he'⟩
  intro ht
  have ho : (1 : Localization.AtPrime P) ∈ maximalIdeal _ := by
    rw [← he',mem_colon,one_mul]
    exact ht
  exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal _).ne_top ho

theorem no_split_socle [IsLocalRing A] (hd : I ⊓ I.annihilator = ⊥)
    (he : I = colon ⊥ t) (hp : maximalIdeal A ∈ associated (I ⊔ I.annihilator))
    (h : Deep A 2) : False := by
  obtain ⟨_,s,hs,hc⟩ := hp
  obtain ⟨a,ha,hl⟩ := length_iff_depth.mpr h
  have hm := hl.closed
  obtain ⟨b,hb,hl⟩ := hl
  apply hs
  apply split_socle hd hb (by rw [he];exact regular_single_colon ha) (regular_annihilator ha)
  · rwa [mul_comm,← mem_colon,hc]
  · rw [mul_comm,← mem_colon,hc]
    exact hl.closed

end BUFM.Geometry.FlatCut

end
end


-- Positive.DomainFromLocalTest
section


/-! # Domain property from normality or depth two at each prime of a local ring -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem no_domain_pair [IsDomain A] (he : I = colon ⊥ t)
    (h : I ⊔ I.annihilator ≠ ⊤) : False := by
  by_cases ht : t = 0
  · exact (Ideal.ne_top_iff_one _).mp h ((show I ≤ I ⊔ I.annihilator from le_sup_left)
      (by rw [he,mem_colon,ht,mul_zero];exact zero_mem _))
  have hh : I = ⊥ := by
    rw [he]
    apply le_bot_iff.mp
    intro a ha
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp ha))).resolve_right ht)
  exact h (by rw [hh,Submodule.annihilator_bot,sup_top_eq])

theorem NormalOrTwo.domain [IsLocalRing A] [IsNoetherianRing A] (h : NormalOrTwo A) :
    IsDomain A := by
  obtain ⟨I,hI⟩ := exists_associated (I:=(⊥:Ideal A)) bot_ne_top
  obtain ⟨hi,t,_,he⟩ := hI
  by_cases hn : I=⊥
  · exact domain_of_bot (hn ▸ hi)
  have hne : I ⊔ I.annihilator ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    (sup_le (le_maximalIdeal hi.ne_top) (le_maximalIdeal (annihilator_ne_top hn)))
  obtain ⟨P,hP⟩ := exists_associated hne
  haveI := hP.1
  have hs := associated_local hP
  rw [Ideal.map_sup,map_annihilator] at hs
  have ht : Ideal.map (localMap P) I = colon ⊥ (localMap P t) := by
    rw [← he,map_single_colon,Ideal.map_bot]
  have hd := congrArg (Ideal.map (localMap P)) (h.trivial_inf I)
  rw [map_inf,map_annihilator,Ideal.map_bot] at hd
  rcases h P with hdom|hdeep
  · haveI := hdom.2.1
    exact (no_domain_pair ht (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (associated_le hs))).elim
  exact (no_split_socle hd ht hs hdeep).elim

end BUFM.Geometry.FlatCut

end
end


-- Positive.PrincipalAssociatedNormal
section


/-! # Every associated prime of a nonzero principal quotient lies on the normal locus -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem NormalOrTwo.principal [IsDomain A] [IsNoetherianRing A] [P.IsPrime]
    (h : NormalOrTwo A) (ha : a ≠ 0) (hp : P ∈ associated (Ideal.span {a})) :
    NormalLocal (Localization.AtPrime P) := by
  refine (h P).resolve_right fun h₂ ↦ associated_at_prime (n:=0) hp ?_
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  have hm : localMap P a ∈ maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr
      (associated_le hp (Ideal.subset_span (Set.mem_singleton _)))
  have hr : RegularMod (⊥ : Ideal A) a := fun _ ht ↦
    Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp ht))).resolve_right ha)
  have hr' := regular_at_prime (P:=P) hr
  rw [Ideal.map_bot] at hr'
  have hd := (length_iff_depth.mpr h₂).drop (n:=1) hr' hm
  rwa [aug,bot_sup_eq,← Set.image_singleton (f:=localMap P),← Ideal.map_span] at hd

end BUFM.Geometry.FlatCut

end
end


-- Positive.DenominatorAtPrime
section



/-! # An integral fraction has a denominator outside every prime where the ring is normal -/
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

open IsLocalization
variable {Q U V : Ideal A}


variable [IsDomain A]

theorem denominator_at_normal [P.IsPrime] (h : NormalLocal (Localization.AtPrime P))
    {z : FractionRing A} (hz : IsIntegral A z) :
    ∃ d ∉ P, ∃ u : A, z * algebraMap A (FractionRing A) d = algebraMap A _ u := by
  let D := Localization.AtPrime P
  have h' : IsIntegral D z := hz.tower_top
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp h.2.2 h'
  obtain ⟨⟨u,d,hd⟩,he⟩ := IsLocalization.surj P.primeCompl y
  refine ⟨d,hd,u,?_⟩
  rw [← hy,IsScalarTower.algebraMap_apply A D _ d,
    IsScalarTower.algebraMap_apply A D _ u,← map_mul,he]

end BUFM.Geometry.FlatCut

end
end


-- Positive.IntegralityByAssociated
section


/-! # A principal quotient detects the failure of integrality in the base ring -/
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

open IsLocalization
variable {Q U V : Ideal A}


theorem NormalOrTwo.integrally_closed [IsDomain A] [IsNoetherianRing A] (h : NormalOrTwo A) :
    IsIntegrallyClosed A := by
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro z hz
  obtain ⟨a,b,he⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
  have he' := IsLocalization.eq_mk'_iff_mul_eq.mp he.symm
  have hm : a ∈ Ideal.span {b.val} := by
    by_contra hn
    obtain ⟨P,hP,hl⟩ := associated_of_not_mem hn
    haveI := hP.1
    obtain ⟨d,hd,u,hu⟩ := denominator_at_normal (h.principal (nonZeroDivisors.ne_zero b.property) hP) hz
    apply hd
    refine hl (mem_colon.mpr (Ideal.mem_span_singleton.mpr ⟨u,?_⟩))
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul,map_mul,← he',← hu]
    rw [mul_left_comm,← mul_assoc,mul_comm _ (algebraMap A _ b.val)]
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨u,?_⟩
  rw [← he]
  rw [IsLocalization.eq_mk'_iff_mul_eq,← map_mul,mul_comm,← hu]

theorem NormalOrTwo.normal [IsLocalRing A] [IsNoetherianRing A] (h : NormalOrTwo A) :
    NormalLocal A := by
  haveI := h.domain
  exact ⟨inferInstance,inferInstance,h.integrally_closed⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularLocalization
section


/-! # The only remaining regular-ring inputs are localization and normality -/
noncomputable section
namespace BUFM.Geometry
open Conormal IsLocalRing
universe u
set_option maxHeartbeats 1200000

structure RegularLocalization.{v} : Prop where
  reg : FlatCut.LocalizationRegular.{v}
  /-- Serre's criterion (Matsumura, Chapter 6) in the equivalent local form.
  At each prime of the quotient, either the local ring is normal or
  it has depth at least two. -/
  serre : ∀ {A : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A),
    J ≠ ⊤ → (∀ Q : Ideal A, ∀ [Q.IsPrime], J ≤ Q →
      NormalLocal (layer J Q) ∨ Deep (layer J Q) 2) → NormalLocal (A ⧸ J)

theorem RegularLocalization.facts (h : RegularLocalization.{u}) (H : Parameters.DimensionTheorems.{u}) :
    RegularFacts.{u} :=
  ⟨h.reg,fun _ ↦ FlatCut.regular_cut H h.reg,h.serre⟩

end BUFM.Geometry

end
end


-- Positive.TameNormalWords
section


/-! # Multiplication of tame inertia and Frobenius words -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {G F : Type u} [Group G] [Group F] {p q : ℕ} {σ τ : G} {x y : F}

def word (σ τ : G) (a : ℕ × ℕ) := τ ^ a.1 * σ ^ a.2

def combine (q : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 + q^a.2*b.1,a.2+b.2)

theorem powers (h : σ * τ = τ ^ q * σ) (n : ℕ) :
    SemiconjBy (σ ^ n) τ (τ ^ (q^n)) := by
  induction n with
  | zero => simp [SemiconjBy]
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_mul τ]
    exact ((show SemiconjBy σ τ (τ ^ q) from h).pow_right _).mul_left ih

theorem word_mul (h : σ * τ = τ ^ q * σ) (a b : ℕ × ℕ) :
    word σ τ (combine q a b) = word σ τ a * word σ τ b := by
  have he : σ ^ a.2 * τ ^ b.1 = (τ ^ (q^a.2)) ^ b.1 * σ ^ a.2 :=
    (powers h a.2).pow_right _
  simp only [word,combine,pow_add,pow_mul]
  rw [mul_assoc (τ ^ a.1) (σ ^ a.2),← mul_assoc (σ ^ a.2),he]
  simp only [mul_assoc]

theorem residue_exponent {d : ℕ} (h : y ^ d = 1) (l : ℕ) :
    y ^ (l : ZMod d).val = y ^ l := by
  rw [ZMod.val_natCast]
  calc
    _ = y ^ (l % d + d * (l/d)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

end BUFM.Tame

end
end


-- Positive.TameProcyclicCoordinates
section


/-! # Finite projections of the two procyclic tame coordinates -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {G F : Type u} [Group G] [Group F] {p q : ℕ} {σ τ : G} {x y : F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The quotient with inertia Z_p and residue group the profinite completion
of the integers. Only finite projections of the product coordinates are used. -/
structure Coordinates (p q : ℕ) (σ τ : G) : Prop where
  action : σ * τ = τ ^ q * σ
  dense : DenseRange (word σ τ)
  residues : ∀ n m : ℕ, 0 < m → ∃ d : G → ZMod (p^n) × ZMod m,
    IsLocallyConstant d ∧ ∀ a, d (word σ τ a) = (↑a.1,↑a.2)

omit [IsTopologicalGroup G] in
theorem Coordinates.mapping [Finite F] (C : Coordinates p q σ τ)
    (x y : F) (hy : ∃ n : ℕ, y^(p^n) = 1) :
    ∃ f : G → F, IsLocallyConstant f ∧ ∀ a, f (word σ τ a) = word x y a := by
  obtain ⟨n,hn⟩ := hy
  obtain ⟨d,hd,he⟩ := C.residues n (orderOf x) (orderOf_pos x)
  let r : ZMod (p^n) × ZMod (orderOf x) → F := fun a ↦ y ^ a.1.val * x ^ a.2.val
  refine ⟨r ∘ d, hd.comp _,fun a ↦ ?_⟩
  rw [Function.comp_apply,he]
  simp only [r,word,residue_exponent hn,residue_exponent (pow_orderOf_eq_one x)]

theorem Coordinates.multiplicative (C : Coordinates p q σ τ)
    (h : x * y = y ^ q * x) {f : G → F} (hf : IsLocallyConstant f)
    (he : ∀ a, f (word σ τ a) = word x y a) : ∀ a b, f (a * b) = f a * f b := by
  letI : TopologicalSpace F := ⊥
  haveI : DiscreteTopology F := ⟨rfl⟩
  let l : G × G → F := fun a ↦ f (a.1 * a.2)
  let r : G × G → F := fun a ↦ f a.1 * f a.2
  have hl : Continuous l := hf.continuous.comp (continuous_fst.mul continuous_snd)
  have hr : Continuous r := ((hf.comp_continuous continuous_fst).mul
    (hf.comp_continuous continuous_snd)).continuous
  have hv : l = r := by
    apply (C.dense.prodMap C.dense).equalizer hl hr
    ext ⟨a,b⟩
    change f (word σ τ a * word σ τ b) = f (word σ τ a) * f (word σ τ b)
    rw [← word_mul C.action,he,he,he,word_mul h]
  exact fun a b ↦ congrFun hv (a,b)

end BUFM.Tame

end
end
