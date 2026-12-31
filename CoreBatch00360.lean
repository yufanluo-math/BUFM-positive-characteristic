import CoreBatch00352
import CoreBatch00313
import BUFM.HeightGenerators
import CoreBatch00332


-- Positive.LocalizingAMinimalPrimeOfTheEquations
section


/-! # The localized equations isolate the closed point -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

variable [Q.IsPrime] {d : ℕ}

theorem localized (h : Q ∈ I.minimalPrimes) :
    maximalIdeal (Localization.AtPrime Q) ∈ (I.map (atP Q)).minimalPrimes := by
  have he : (maximalIdeal (Localization.AtPrime Q)).comap (atP Q) = Q :=
    IsLocalization.AtPrime.comap_maximalIdeal _ _
  refine ⟨⟨inferInstance,Ideal.map_le_iff_le_comap.mpr (by rw [he];exact h.1.2)⟩,?_⟩
  intro J hJ hj
  haveI := hJ.1
  have h' : Q ≤ J.comap (atP Q) :=
    h.2 ⟨Ideal.comap_isPrime _ _,Ideal.map_le_iff_le_comap.mp hJ.2⟩
      ((Ideal.comap_mono hj).trans he.le)
  have ht := Ideal.map_mono (f:=atP Q) (he.le.trans h')
  dsimp only [atP] at ht
  rwa [IsLocalization.map_comap Q.primeCompl,IsLocalization.map_comap Q.primeCompl] at ht

theorem localized_equations (y : Fin d → R) (h : Q ∈ (equations y).minimalPrimes) :
    maximalIdeal (Localization.AtPrime Q) ∈ (equations (atP Q ∘ y)).minimalPrimes := by
  have he := localized h
  rwa [equations,Ideal.map_span,← Set.range_comp] at he
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.KrullHeightForAnyFiniteListOfEquations
section


/-! # Krull's height theorem for arbitrary finite lists of equations -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

def Bound (n : ℕ) : Prop :=
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
    (y : Fin n → A) (P : Ideal A) [P.IsPrime], P ∈ (equations y).minimalPrimes →
      ringKrullDim (Localization.AtPrime P) ≤ n

theorem localize {n : ℕ}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (y : Fin n → A), maximalIdeal A ∈ (equations y).minimalPrimes →
      ∀ P : Ideal A, P.IsPrime → P < maximalIdeal A → P.height < n) : Bound.{u} n := by
  intro A _ _ y P _ hp
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  have hs := h _ (localized_equations y hp)
  rw [← localization_max (maximalIdeal B) le_rfl,
    IsLocalization.AtPrime.ringKrullDim_eq_height (maximalIdeal B),← WithBot.coe_natCast,
    WithBot.coe_le_coe,Ideal.height_eq_primeHeight,Ideal.primeHeight]
  apply Order.height_le_coe_iff.mpr
  intro q hq
  have ht := hs q.asIdeal q.isPrime hq
  rw [Ideal.height_eq_primeHeight] at ht
  exact ht

theorem height (n : ℕ) : Bound.{u} n := by
  induction n with
  | zero =>
    apply localize
    intro A _ _ _ y hm P _ hp
    obtain ⟨i,_⟩ := misses hp hm
    exact Fin.elim0 i
  | succ n ih =>
    apply localize
    intro A _ _ _ y hm P _ hp
    obtain ⟨Q,hQ,hpq,hq,hc⟩ := preceding hp
    obtain ⟨z,hz⟩ := one_fewer hq hc hm
    have ht := ih z Q hz
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,← WithBot.coe_natCast,
      WithBot.coe_le_coe] at ht
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)]
    exact (Ideal.height_mono hpq).trans ht
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.FiniteDimensionsFromTheHeightTheorem
section






/-! # Finiteness of local dimensions from the height theorem -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

omit [IsLocalRing R] in
theorem finite_height (Q : Ideal R) [Q.IsPrime] :
    ∃ a : ℕ, ringKrullDim (Localization.AtPrime Q) = a := by
  obtain ⟨m,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian Q)
  have hQ : Q ∈ (equations y).minimalPrimes := by
    rw [show equations y = Q from hy]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have h := height m y Q hQ
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,← WithBot.coe_natCast] at h
  have ht : Q.height ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (WithBot.coe_le_coe.mp h) (by simp))
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp ht
  exact ⟨a,by rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,← ha,WithBot.coe_natCast]⟩

theorem finite_dimension :
    ∃ a : ℕ, ringKrullDim R = a := by
  obtain ⟨a,ha⟩ := finite_height (maximalIdeal R)
  exact ⟨a,(localization_max (maximalIdeal R) le_rfl).symm.trans ha⟩


theorem prime_off_closed (w : Fin n → R) (hw : equations w ≤ maximalIdeal R)
    (hd : (n : WithBot ℕ∞) < ringKrullDim R) :
    ∃ Q : Ideal R, Q.IsPrime ∧ equations w ≤ Q ∧ Q ≠ maximalIdeal R := by
  obtain ⟨Q,hQ,_⟩ := Ideal.exists_minimalPrimes_le hw
  haveI := hQ.1.1
  refine ⟨Q,hQ.1.1,hQ.1.2,?_⟩
  intro h
  have hu := height n w Q hQ
  rw [localization_max Q h.ge] at hu
  exact not_lt_of_ge hu hd
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.IsolatingAGivenPrimeByItsHeight
section


/-! # Isolating a prime by as many equations as its height -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

omit [IsLocalRing R] in
theorem isolate [P.IsPrime] (hh : ringKrullDim (Localization.AtPrime P) = (h:WithBot ℕ∞)) :
    ∃ w : Fin h → R, P ∈ (equations w).minimalPrimes := by
  let S := Localization.AtPrime P
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hl : Lower (⊥ : Ideal S) 0 := fun _ _ _ _ ↦ by simp
  obtain ⟨z,hz,hc⟩ := cut hh hl (k:=h) (by omega)
  obtain ⟨w,hw⟩ := Patch.clear_equations z
  change equations z = Ideal.map (atP P) (equations w) at hw
  have he : (maximalIdeal S).comap (atP P) = P :=
    IsLocalization.AtPrime.comap_maximalIdeal S P
  have hw' : equations w ≤ P :=
    (Ideal.map_le_iff_le_comap.mp (hw.ge.trans hz)).trans he.le
  refine ⟨w,⟨inferInstance,hw'⟩,?_⟩
  intro D hd hdp
  haveI := hd.1
  haveI := remains_prime hdp
  have ht := hc (D.map (atP P))
    (sup_le bot_le (hw.le.trans (Ideal.map_mono hd.2)))
  have h' := congrArg (Ideal.comap (atP P)) ht
  rw [contract hdp,he] at h'
  exact h'.ge
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.SeparatingOneMinimalPrimeFromTheOthers
section


/-! # An element vanishing on the other components -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

def residual (I P : Ideal R) := sInf (I.minimalPrimes \ {P})

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem meet_outside [P.IsPrime] (S : Set (Ideal R)) (hs : S.Finite)
    (h : ∀ D ∈ S, ¬ D ≤ P) : ¬ sInf S ≤ P := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    rw [sInf_empty,top_le_iff]
    exact (inferInstance : P.IsPrime).ne_top
  | @insert i S hi hs ih =>
    rw [sInf_insert,(inferInstance : P.IsPrime).inf_le]
    exact not_or.mpr ⟨h i (Set.mem_insert _ _),ih fun D hD ↦ h D (Set.mem_insert_of_mem _ hD)⟩

theorem separator [P.IsPrime] (hp : P ∈ I.minimalPrimes) (hn : P ≠ maximalIdeal R) :
    ∃ t : R, t ∈ maximalIdeal R ∧ t ∈ residual I P ∧ t ∉ P := by
  have he : ¬ residual I P ≤ P := by
    apply meet_outside _ ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).diff)
    rintro D ⟨hd,hn'⟩ hl
    exact hn' (Set.mem_singleton_iff.mpr (le_antisymm hl (hp.2 hd.1 hl)))
  have hg : ¬ maximalIdeal R ⊓ residual I P ≤ P := by
    rw [hp.1.1.inf_le]
    exact not_or.mpr ⟨fun h ↦ hn (le_antisymm (le_maximalIdeal hp.1.1.ne_top) h),he⟩
  obtain ⟨t,⟨h₁,h₂⟩,h₃⟩ := Set.not_subset.mp hg
  exact ⟨t,h₁,h₂,h₃⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem split_components (hp : P ∈ I.minimalPrimes) (J : Ideal R) :
    ((P ⊔ J) ⊓ (residual I P ⊔ J)).radical = (I ⊔ J).radical := by
  have h : {P} ∪ (I.minimalPrimes \ {P}) = I.minimalPrimes := by
    ext x
    simp only [Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
    by_cases hx : x = P
    · simp [hx,hp]
    · simp [hx]
  simpa only [sInf_singleton] using union_cut h J
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.OneEquationOnAPositiveDimensionalDomain
section


/-! # Cutting a nonzero element on one irreducible component -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

variable [IsDomain R]

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem positive_height [P.IsPrime] (hx : x ≠ 0) (hp : x ∈ P) : 1 ≤ P.primeHeight := by
  have ht : (⊥ : Ideal R) < P := bot_lt_iff_ne_bot.mpr fun h ↦
    hx (by rw [h] at hp;exact hp)
  haveI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
  have h := Ideal.primeHeight_add_one_le_of_lt ht
  exact le_trans (by simp) h

omit [IsNoetherianRing R] in
theorem positive_dimension (hd : ringKrullDim R = (d:WithBot ℕ∞))
    (hx : x ≠ 0) (hm : x ∈ maximalIdeal R) : 0 < d := by
  have h := positive_height hx hm
  rw [max_height hd] at h
  exact Nat.succ_le_iff.mp (by exact_mod_cast h)

theorem extend_parameter (hd : ringKrullDim R = ((b+1:ℕ):WithBot ℕ∞)) (hx : x ≠ 0) :
    ∃ z : Fin b → R, equations z ≤ maximalIdeal R ∧
      ∀ J : Ideal R, J.IsPrime → x ∈ J → equations z ≤ J → J = maximalIdeal R := by
  have hl : Lower (Ideal.span {x}) 1 := by
    intro P hp h _
    simpa only [Nat.cast_one] using positive_height hx ((Ideal.span_singleton_le_iff_mem P).mp h)
  obtain ⟨z,hz,he⟩ := cut hd hl (k:=b) (by omega)
  exact ⟨z,hz,fun J _ hj h ↦ he _ (sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hj) h)⟩
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.AOneDimensionalSectionWithPrescribedLastParameter
section


/-! # A section of one component with a prescribed last parameter -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

variable [P.IsPrime]

theorem lift_section (hx : x ∉ P) (hm : x ∈ maximalIdeal R) :
    ∃ b : ℕ, ringKrullDim (R ⧸ P) = ((b+1:ℕ):WithBot ℕ∞) ∧
      ∃ z : Fin b → R, equations z ≤ maximalIdeal R ∧
      ∀ D : Ideal R, D.IsPrime → P ≤ D → x ∈ D → equations z ≤ D → D = maximalIdeal R := by
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  letI := IsLocalRing.of_surjective' q hq
  let M := maximalIdeal (R ⧸ P)
  have he : M.comap q = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq)
  have hx' : q x ≠ 0 := fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm' : q x ∈ M := show x ∈ M.comap q from he.ge hm
  obtain ⟨a,ha⟩ := finite_dimension (R:=R ⧸ P)
  have hp := positive_dimension ha hx' hm'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨y,hy,hs⟩ := extend_parameter ha hx'
  choose z hz using fun i ↦ hq (y i)
  refine ⟨b,ha,z,equations_le.mpr ?_,?_⟩
  · intro i
    apply he.le
    rw [Ideal.mem_comap,hz]
    exact equations_le.mp hy _
  intro D hD hd dx dz
  have hk : RingHom.ker q ≤ D := by rwa [show RingHom.ker q = P from Ideal.mk_ker]
  have ht : D.map q = M := by
    apply hs _ (Ideal.map_isPrime_of_surjective hq hk) (Ideal.mem_map_of_mem _ dx)
    apply equations_le.mpr
    intro i
    rw [← hz i]
    exact Ideal.mem_map_of_mem _ (equations_le.mp dz i)
  have h' := congrArg (Ideal.comap q) ht
  rwa [Ideal.comap_map_of_surjective' q hq,sup_eq_left.mpr hk,he] at h'

theorem section_nonempty (z : Fin b → R) (hz : equations z ≤ maximalIdeal R)
    (hd : (b : WithBot ℕ∞) < ringKrullDim (R ⧸ P)) :
    ∃ U : Ideal R, U.IsPrime ∧ P ⊔ equations z ≤ U ∧ U ≠ maximalIdeal R := by
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  letI := IsLocalRing.of_surjective' q hq
  let M := maximalIdeal (R ⧸ P)
  have he : M.comap q = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq)
  have hy : equations (q ∘ z) ≤ M :=
    equations_le.mpr fun i ↦ show z i ∈ M.comap q from he.ge (equations_le.mp hz i)
  obtain ⟨U,hU,hu,hn⟩ := prime_off_closed _ hy hd
  refine ⟨U.comap q,Ideal.comap_isPrime _ _,sup_le ?_ ?_,?_⟩
  · intro y h
    rw [Ideal.mem_comap,show q y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h]
    exact U.zero_mem
  · exact equations_le.mpr (fun i ↦ equations_le.mp hu i)
  intro h
  exact hn (le_antisymm (le_maximalIdeal hU.ne_top)
    ((Ideal.comap_le_comap_iff_of_surjective q hq M U).mp (he.trans h.symm).le))
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.TheOtherComponentsAfterCutting
section


/-! # The complementary union of components after cutting -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

theorem other_section (hp : P ∈ (equations w).minimalPrimes)
    (hz : equations z ≤ maximalIdeal R) (hx : x ∈ maximalIdeal R)
    (h : ∀ D : Ideal R, D.IsPrime → P ≤ D → x ∈ D → equations z ≤ D → D = maximalIdeal R)
    (hd : ((n+k+1:ℕ):WithBot ℕ∞) < ringKrullDim R) :
    ∃ V : Ideal R, V.IsPrime ∧ residual (equations w) P ⊔ equations z ≤ V ∧
      V ≠ maximalIdeal R := by
  let a : Fin 1 → R := fun _ ↦ x
  have hw : equations w ≤ maximalIdeal R := hp.1.2.trans (le_maximalIdeal hp.1.1.ne_top)
  have he : equations (Fin.append (Fin.append w z) a) ≤ maximalIdeal R := by
    rw [appended,appended]
    exact sup_le (sup_le hw hz) (equations_le.mpr fun _ ↦ hx)
  obtain ⟨V,hV,hv,hn⟩ := prime_off_closed _ he hd
  rw [appended,appended,sup_le_iff,sup_le_iff] at hv
  have hvx : x ∈ V := equations_le.mp hv.2 0
  obtain ⟨D,hD,hdv⟩ := Ideal.exists_minimalPrimes_le hv.1.1
  have hne : D ≠ P := fun he ↦ hn (h V hV (he.ge.trans hdv) hvx hv.1.2)
  have hle : residual (equations w) P ≤ D :=
    sInf_le (show D ∈ (equations w).minimalPrimes \ {P} from ⟨hD,hne⟩)
  exact ⟨V,hV,sup_le (hle.trans hdv) hv.1.2,hn⟩

omit [IsNoetherianRing R] in
theorem closed_intersection {J : Ideal R} (hx : x ∈ J) (hp : P ≤ maximalIdeal R)
    (hj : J ≤ maximalIdeal R) (hz : equations z ≤ maximalIdeal R)
    (h : ∀ D : Ideal R, D.IsPrime → P ≤ D → x ∈ D → equations z ≤ D → D = maximalIdeal R) :
    ((P ⊔ equations z) ⊔ (J ⊔ equations z)).radical = maximalIdeal R := by
  refine primary_at_closed (sup_le (sup_le hp hz) (sup_le hj hz)) ?_
  intro D hD hd
  rw [sup_le_iff,sup_le_iff,sup_le_iff] at hd
  exact h D hD hd.1.1 (hd.2.1 hx) hd.1.2
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.TheDimensionFormulaFromTopLocalCohomology
section


/-! # The dimension formula from top local cohomology -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}
open Punctured
variable [IsNoetherianRing R] [IsLocalRing R] {n d h b k : ℕ}
    {w : Fin n → R} {z : Fin k → R}

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [P.IsPrime]

theorem lower_on_component (C : LocalCohomology.{u})
    (hp : P ∈ (equations w).minimalPrimes) (hne : P ≠ maximalIdeal R) :
    ringKrullDim R ≤ n + ringKrullDim (R ⧸ P) := by
  obtain ⟨t,ht,ht',htp⟩ := separator hp hne
  obtain ⟨b,hb,z,hz,hsec⟩ := lift_section htp ht
  rw [hb,← Nat.cast_add,← Nat.add_assoc]
  apply le_of_not_gt
  intro hd
  obtain ⟨U,hu,hu₁,hu₂⟩ :=
    section_nonempty (P:=P) z hz (by rw [hb]; exact_mod_cast Nat.lt_succ_self b)
  obtain ⟨V,hv,hv₁,hv₂⟩ := other_section hp hz ht hsec hd
  obtain ⟨a,ha⟩ := finite_dimension (R:=R)
  rw [ha] at hd
  have hda : n + b + 1 < a := Nat.cast_lt.mp hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨H⟩ := C (R:=R) (d:=k) ha
  apply meet H (Fin.append w z) (by omega) hu₁ hu hu₂ hv₁ hv hv₂
    (by rw [appended]; exact split_components hp _)
  exact closed_intersection ht' (le_maximalIdeal hp.1.1.ne_top)
    ((le_sup_left.trans hv₁).trans (le_maximalIdeal hv.ne_top)) hz hsec

theorem formula (C : LocalCohomology.{u}) (P : Ideal R) [P.IsPrime] :
    ringKrullDim R = ringKrullDim (Localization.AtPrime P) + ringKrullDim (R ⧸ P) := by
  refine le_antisymm ?_ (interval P)
  by_cases h : P = maximalIdeal R
  · rw [localization_max P h.ge]
    letI := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    obtain ⟨d,hd⟩ := finite_dimension (R:=R ⧸ P)
    rw [hd]
    exact le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le d)
  obtain ⟨n,hn⟩ := finite_height P
  obtain ⟨w,hw⟩ := isolate hn
  rw [hn]
  exact lower_on_component C hw h

theorem dimensions (C : LocalCohomology.{u}) : DimensionTheorems.{u} :=
  ⟨fun {_ _ _ m} ↦ height m,fun _ ↦ formula C _⟩
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.ComparingHeightsByLiftingSubprimes
section



/-! # Comparing heights by lifting smaller primes -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

def RelativeDown (a : R →+* A) (b : R →+* B) : Prop :=
  ∀ x : PrimeSpectrum A, ∀ y : PrimeSpectrum B, x.asIdeal.comap a = y.asIdeal.comap b →
    ∀ z : PrimeSpectrum A, z < x → ∃ t : PrimeSpectrum B, t < y ∧
      z.asIdeal.comap a = t.asIdeal.comap b

theorem RelativeDown.bound (h : RelativeDown a b) (n : ℕ)
    (x : PrimeSpectrum A) (y : PrimeSpectrum B)
    (he : x.asIdeal.comap a = y.asIdeal.comap b) (hy : Order.height y ≤ n) :
    Order.height x ≤ n := by
  induction n generalizing x y with
  | zero =>
    apply Order.height_le_coe_iff.mpr
    intro z hz
    obtain ⟨t,ht,_⟩ := h x y he z hz
    have hh := Order.height_le_coe_iff.mp hy t ht
    rw [Nat.cast_zero] at hh
    exact False.elim (not_lt_of_ge bot_le hh)
  | succ n ih =>
    apply Order.height_le_coe_iff.mpr
    intro z hz
    obtain ⟨t,ht,hz'⟩ := h x y he z hz
    have hh := Order.height_le_coe_iff.mp hy t ht
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at hh ⊢
    exact ih z t hz' hh

theorem RelativeDown.dim [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] (h : RelativeDown a b)
    (he : (maximalIdeal A).comap a = (maximalIdeal B).comap b) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=A)
  obtain ⟨c,hc⟩ := HeightBound.finite_dimension (R:=B)
  have hle : (maximalIdeal A).primeHeight ≤ c :=
    h.bound c ⟨maximalIdeal A,inferInstance⟩ ⟨maximalIdeal B,inferInstance⟩ he
      (max_height hc).le
  rw [max_height hd] at hle
  rw [hd,hc,Nat.cast_le]
  exact Nat.cast_le.mp hle
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.GoingDownAfterTakingTheExtendedQuotient
section


/-! # Going down for quotients by an extended ideal -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

abbrev reduceBy (f : R →+* S) (I : Ideal R) := (Ideal.Quotient.mk (I.map f)).comp f

theorem flat_down (hf : Flat f) {J : Ideal S} [J.IsPrime] [P.IsPrime] (h : P ≤ J.comap f) :
    ∃ D : Ideal S, D.IsPrime ∧ D ≤ J ∧ D.comap f = P := by
  letI := f.toAlgebra
  haveI : Module.Flat R S := hf
  have hd : GeneralizingMap (PrimeSpectrum.comap f) :=
    (Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap
      (R:=R) (S:=S)).mp inferInstance
  let x : PrimeSpectrum R := ⟨P,inferInstance⟩
  let y : PrimeSpectrum S := ⟨J,inferInstance⟩
  obtain ⟨z,hz,h'⟩ := hd ((PrimeSpectrum.le_iff_specializes x (PrimeSpectrum.comap f y)).mp h)
  exact ⟨z.asIdeal,z.isPrime,(PrimeSpectrum.le_iff_specializes _ _).mpr hz,
    congrArg PrimeSpectrum.asIdeal h'⟩

theorem lifted (hf : Flat f) (y : PrimeSpectrum (S ⧸ I.map f))
    [P.IsPrime] (hi : I ≤ P) (hp : P ≤ y.asIdeal.comap (reduceBy f I)) :
    ∃ t : PrimeSpectrum (S ⧸ I.map f), t ≤ y ∧ t.asIdeal.comap (reduceBy f I) = P := by
  let q := Ideal.Quotient.mk (I.map f)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hy : P ≤ (y.asIdeal.comap q).comap f := hp
  obtain ⟨D,hD,hd,he⟩ := flat_down hf hy
  have hk : RingHom.ker q ≤ D := by
    rw [show RingHom.ker q = I.map f from Ideal.mk_ker,Ideal.map_le_iff_le_comap,he]
    exact hi
  refine ⟨⟨D.map q,Ideal.map_isPrime_of_surjective hq hk⟩,Ideal.map_le_iff_le_comap.mpr hd,?_⟩
  change ((D.map q).comap q).comap f = _
  rw [Ideal.comap_map_of_surjective' q hq,sup_eq_left.mpr hk,he]
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.TheOrderedSpectrumOfALocalizedQuotient
section


/-! # The order on primes of a localized quotient -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [Q.IsPrime]

theorem above_equations (I : Ideal R) (f : R →+* S) (D : Ideal (S ⧸ I.map f)) :
    I ≤ D.comap (reduceBy f I) := by
  intro y hy
  change Ideal.Quotient.mk (I.map f) (f y) ∈ D
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hy)]
  exact D.zero_mem

theorem reflect_le (D E : Ideal (layer I Q))
    (h : D.comap (project I Q) ≤ E.comap (project I Q)) : D ≤ E := by
  let q := Ideal.Quotient.mk (I.map (localMap Q))
  apply (Ideal.comap_le_comap_iff_of_surjective q Ideal.Quotient.mk_surjective _ _).mp
  have h' : (D.comap q).comap (localMap Q) ≤ (E.comap q).comap (localMap Q) := h
  have hc := Ideal.map_mono (f:=localMap Q) h'
  unfold localMap at hc
  rwa [IsLocalization.map_comap Q.primeCompl,IsLocalization.map_comap Q.primeCompl] at hc

theorem relative (hf : Flat f) (I : Ideal R) (Q : Ideal R) [Q.IsPrime] :
    RelativeDown (project I Q) (reduceBy f I) := by
  intro x y he z hz
  let P := z.asIdeal.comap (project I Q)
  have h₁ : P ≤ y.asIdeal.comap (reduceBy f I) := by
    rw [← he]
    exact Ideal.comap_mono ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hz).le
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨t,ht,hc⟩ := lifted hf y (P:=P) (above_equations I (localMap Q) z.asIdeal) h₁
  refine ⟨t,lt_of_le_of_ne ht ?_,hc.symm⟩
  intro h
  subst t
  exact not_le_of_gt hz ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
    (reflect_le _ _ (he.trans hc).le))
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.TheClosedPointOfAQuotient
section


/-! # Contraction of the closed point of a quotient -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

def localQuotient [IsLocalRing S] (hi : I ≤ Q) (h : (maximalIdeal S).comap f = Q) :
    IsLocalRing (S ⧸ I.map f) := by
  have hle : I.map f ≤ maximalIdeal S := Ideal.map_le_iff_le_comap.mpr (hi.trans h.ge)
  have hne := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hle
  haveI := Ideal.Quotient.nontrivial hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem point [IsLocalRing S] [IsLocalRing (S ⧸ I.map f)] :
    (maximalIdeal (S ⧸ I.map f)).comap (reduceBy f I) = (maximalIdeal S).comap f := by
  let q := Ideal.Quotient.mk (I.map f)
  have h : (maximalIdeal (S ⧸ I.map f)).comap q = maximalIdeal S :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
  exact congrArg (Ideal.comap f) h

theorem local_point [Q.IsPrime] [IsLocalRing (layer I Q)] :
    (maximalIdeal (layer I Q)).comap (project I Q) = Q :=
  (point (I:=I) (f:=localMap Q)).trans
    (IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime Q) Q)

def localBase [Q.IsPrime] (hi : I ≤ Q) : IsLocalRing (layer I Q) :=
  localQuotient (f:=localMap Q) hi
    (IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime Q) Q)

theorem lower [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S] [Q.IsPrime]
    (hf : Flat f) (hq : (maximalIdeal S).comap f = Q) (hi : I ≤ Q) :
    ringKrullDim (layer I Q) ≤ ringKrullDim (S ⧸ I.map f) := by
  haveI := localBase hi
  haveI := localQuotient hi hq
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  exact (relative hf I Q).dim (local_point.trans (point.trans hq).symm)
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.ParametersWithDenominatorsCleared
section



/-! # Parameters in the localized quotient with denominators cleared -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [Q.IsPrime]

theorem parameters_from_base (z : Fin n → layer I Q) :
    ∃ w : Fin n → R, equations z = (equations w).map (project I Q) := by
  let q := Ideal.Quotient.mk (I.map (localMap Q))
  choose t ht using fun i ↦ (show Function.Surjective q from Ideal.Quotient.mk_surjective) (z i)
  obtain ⟨w,hw⟩ := Patch.clear_equations t
  have he : z = q ∘ t := funext fun i ↦ (ht i).symm
  refine ⟨w,?_⟩
  rw [he,equations,Set.range_comp,← Ideal.map_span,hw,Ideal.map_map]
  rfl

theorem from_interval [P.IsPrime] (hi : I ≤ P) (hp : P ≤ Q) :
    ∃ D : Ideal (layer I Q), D.IsPrime ∧ D.comap (project I Q) = P := by
  let q := Ideal.Quotient.mk (I.map (localMap Q))
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ P.map (localMap Q) := by
    rw [show RingHom.ker q = I.map (localMap Q) from Ideal.mk_ker]
    exact Ideal.map_mono hi
  haveI : (P.map (localMap Q)).IsPrime := remains_prime hp
  refine ⟨_,Ideal.map_isPrime_of_surjective hq hk,?_⟩
  rw [project,← Ideal.comap_comap,Ideal.comap_map_of_surjective' q hq,sup_eq_left.mpr hk]
  exact contract hp

theorem base_parameters [IsNoetherianRing R] (hi : I ≤ Q)
    (hd : ringKrullDim (layer I Q) = n) :
    ∃ w : Fin n → R, equations w ≤ Q ∧
      ∀ P : Ideal R, P.IsPrime → I ≤ P → P ≤ Q → equations w ≤ P → P = Q := by
  haveI := localBase hi
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hl : Lower (⊥ : Ideal (layer I Q)) 0 := fun _ _ _ _ ↦ by simp
  obtain ⟨z,hz,h⟩ := cut hd hl (k:=n) (by omega)
  obtain ⟨w,hw⟩ := parameters_from_base z
  rw [hw] at hz
  refine ⟨w,(Ideal.map_le_iff_le_comap.mp hz).trans local_point.le,?_⟩
  intro P hP ip pq hp
  obtain ⟨D,hD,he⟩ := from_interval ip pq
  have ht : equations z ≤ D := hw.le.trans (Ideal.map_le_iff_le_comap.mpr (hp.trans he.ge))
  rw [h D (sup_le bot_le ht),local_point] at he
  exact he.symm
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.LocalDimensionWithZeroDimensionalClosedFibre
section


/-! # Dimension at a flat local map with zero dimensional closed fibre -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S] [Q.IsPrime]

omit [IsNoetherianRing R] [IsNoetherianRing S] [Q.IsPrime] in
theorem closed_quotient
    (hc : ∀ J : Ideal S, J.IsPrime → Q ≤ J.comap f → J = maximalIdeal S)
    [IsLocalRing (S ⧸ I.map f)] (D : Ideal (S ⧸ I.map f)) [D.IsPrime]
    (h : Q ≤ D.comap (reduceBy f I)) : D = maximalIdeal _ := by
  let q := Ideal.Quotient.mk (I.map f)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have he := hc (D.comap q) (Ideal.comap_isPrime _ _) h
  have hm : (maximalIdeal (S ⧸ I.map f)).comap q = maximalIdeal S :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq)
  have hh := congrArg (Ideal.map q) (he.trans hm.symm)
  rwa [Ideal.map_comap_of_surjective q hq,Ideal.map_comap_of_surjective q hq] at hh

theorem upper (hq : (maximalIdeal S).comap f = Q)
    (hc : ∀ J : Ideal S, J.IsPrime → Q ≤ J.comap f → J = maximalIdeal S)
    (hi : I ≤ Q) :
    ringKrullDim (S ⧸ I.map f) ≤ ringKrullDim (layer I Q) := by
  haveI := localBase hi
  haveI := localQuotient hi hq
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  obtain ⟨n,hn⟩ := HeightBound.finite_dimension (R:=layer I Q)
  obtain ⟨w,hw,hp⟩ := base_parameters hi hn
  let M := maximalIdeal (S ⧸ I.map f)
  let b := reduceBy f I
  have hb : M.comap b = Q := point.trans hq
  have hm : equations (b ∘ w) ≤ M :=
    equations_le.mpr fun i ↦ show w i ∈ M.comap b from hb.ge (equations_le.mp hw i)
  rw [hn]
  apply le_of_not_gt
  intro h
  obtain ⟨D,hD,hd,he⟩ := prime_off_closed _ hm h
  have hd' : D.comap b = Q := hp _ (Ideal.comap_isPrime _ _) (above_equations _ _ _)
    ((Ideal.comap_mono (le_maximalIdeal hD.ne_top)).trans hb.le)
    (equations_le.mpr fun i ↦ equations_le.mp hd i)
  exact he (closed_quotient hc D hd'.ge)

theorem dimensions (hf : Flat f) (hq : (maximalIdeal S).comap f = Q)
    (hc : ∀ J : Ideal S, J.IsPrime → Q ≤ J.comap f → J = maximalIdeal S)
    (hi : I ≤ Q) :
    ringKrullDim (S ⧸ I.map f) = ringKrullDim (layer I Q) :=
  le_antisymm (upper hq hc hi) (lower hf hq hi)
end BUFM.Incidence.Completion.Dim

end
end


-- Positive.DimensionOfCompletionAtAClosedPoint
section


/-! # The dimension of the completion at a closed point after quotienting -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [IsNoetherianRing R]

theorem canonical (q : PrimeSpectrum R) (h : q.asIdeal.IsMaximal) (hi : I ≤ q.asIdeal) :
    ringKrullDim (AdicCompletion q.asIdeal R ⧸ I.map (toCompletion q.asIdeal)) =
      ringKrullDim (layer I q.asIdeal) := by
  let f := toCompletion q.asIdeal
  let T := AdicCompletion q.asIdeal R
  letI := complete q.asIdeal
  haveI := maximal h
  letI := isLocalRing_of_isAdicComplete_maximal (extension q.asIdeal)
  haveI := Initial.noetherian (completion_jets q.asIdeal)
  have he : q.asIdeal.map f = maximalIdeal T := eq_maximalIdeal (maximal h)
  have hl : q.asIdeal ≤ (maximalIdeal T).comap f := Ideal.map_le_iff_le_comap.mp he.le
  have hc := (h.eq_of_le (Ideal.comap_ne_top f (maximalIdeal.isMaximal T).ne_top) hl).symm
  have hf : Flat f := flat_of_completion (q:=q)
    ⟨RingEquiv.refl _,fun _ ↦ rfl⟩
  apply dimensions hf hc _ hi
  intro J hJ hj
  exact le_antisymm (le_maximalIdeal hJ.ne_top) (he.ge.trans (Ideal.map_le_iff_le_comap.mpr hj))

theorem completion {q : PrimeSpectrum R} (h : q.asIdeal.IsMaximal)
    (hf : Completes q f) (I : Ideal R) (hi : I ≤ q.asIdeal) :
    ringKrullDim (S ⧸ I.map f) = ringKrullDim (layer I q.asIdeal) := by
  obtain ⟨e,he⟩ := hf
  have hu : e.toRingHom.comp (toCompletion q.asIdeal) = f := RingHom.ext he
  have hi' : I.map f = (I.map (toCompletion q.asIdeal)).map e.toRingHom := by
    rw [Ideal.map_map,hu]
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e hi')).symm.trans
    (canonical q h hi)
end BUFM.Incidence.Completion.Dim

end
end
