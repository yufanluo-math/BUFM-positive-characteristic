import CoreBatch10207
import CoreBatch10208
import BUFM.SingleBranch


-- RedGHighSum
section


/-! # Any separation by a principal section would force codimension at most two -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}


def Near (P : Ideal R) (k : ℕ) : Prop :=
  ringKrullDim R ≤ (k : WithBot ℕ∞) + ringKrullDim (R ⧸ P)

theorem near_mono (h : Near P m) (hm : m ≤ n) : Near P n :=
  le_trans h (add_le_add (Nat.cast_le.mpr hm) le_rfl)

theorem high_sum [Algebra A R] [Algebra.IsIntegral A R] (ha : RegularLocal A)
    (hi : Function.Injective (algebraMap A R)) (ht : 0 < n)
    (hn : ¬ ∃ W : Ideal R, W.IsPrime ∧ I ⊔ J ≤ W ∧ Near W 2) :
    High ((I^n ⊔ J^n).comap (algebraMap A R)) := by
  intro p hp hdim hle
  obtain ⟨W,hW,hW',hw⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (I^n ⊔ J^n) hle
  apply hn
  refine ⟨W,hW',sup_le ?_ ?_,?_⟩
  · intro r hr
    exact hW'.mem_of_pow_mem n (hW (Submodule.mem_sup_left (Ideal.pow_mem_pow hr _)))
  · intro r hr
    exact hW'.mem_of_pow_mem n (hW (Submodule.mem_sup_right (Ideal.pow_mem_pow hr _)))
  · unfold Near
    rw [BUFM.integral_dimension hi,reg_formula (P:=p) ha,quotient_dim hw,Nat.cast_ofNat]
    exact add_le_add hdim le_rfl

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

theorem near_minimal {y : Fin n → R} (hp : P ∈ (equations y).minimalPrimes) :
    Near P n := by
  haveI := hp.1.1
  exact (domain_formula (Q:=P)).le.trans (add_le_add (HeightBound.height _ y _ hp) le_rfl)

omit [IsLocalRing R] [IsDomain R] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] in
theorem principal_height (hp : P ∈ (Ideal.span {x}).minimalPrimes) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤ (1 : WithBot ℕ∞) := by
  rw [← Nat.cast_one]
  exact HeightBound.height 1 (fun _ ↦ x) P (by rw [equations,Set.range_const];exact hp)

theorem near_principal (hp : P ∈ (Ideal.span {x}).minimalPrimes) : Near P 1 := by
  apply near_minimal (y:=fun _ ↦ x)
  rw [equations,Set.range_const]
  exact hp

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGPrincipal
section


/-! # Connectedness in codimension two of a principal hypersurface -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]


theorem principal (hx : x ≠ 0) (hi : x ∈ I ⊓ J)
    (hr : I ⊓ J ≤ (Ideal.span {x}).radical)
    (hp : I ≤ P) (hp' : P ∈ (Ideal.span {x}).minimalPrimes)
    (hq : J ≤ Q) (hq' : Q ∈ (Ideal.span {x}).minimalPrimes) :
    ∃ W : Ideal R, W.IsPrime ∧ I ⊔ J ≤ W ∧ Near W 2 := by
  by_contra hn
  haveI := hp'.1.1
  haveI := hq'.1.1
  obtain ⟨A,_,_,_,_,_,_,f,ha,hf,hfin⟩ := SeriesFibres.has_base (R:=R)
  let K := FractionRing A
  let L := FractionRing R
  letI := f.toAlgebra
  haveI : Module.Finite A R := hfin
  haveI : IsScalarTower A R L := inferInstance
  have hj : Function.Injective (algebraMap A L) := (IsFractionRing.injective R L).comp hf
  letI := (IsFractionRing.lift (K:=K) hj).toAlgebra
  haveI : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (IsFractionRing.lift_algebraMap (K:=K) hj a).symm)
  haveI : Module.Finite K L := FiniteResidueNormalization.fraction_finite (A:=A) (R:=R)
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  haveI := (RegularAscent.normal ha).2.2
  obtain ⟨s,hs,u,he⟩ := multiplier A hx
  refine no_separation A R K L hs he hi hr hp hq ?_
  intro t ht
  have hh := high_sum (A:=A) ha hf ht hn
  have hb (U : Ideal R) [U.IsPrime] (hU : U ∈ (Ideal.span {x}).minimalPrimes) :
      ¬ (I^t ⊔ J^t).comap f ≤ U.comap f :=
    hh _ ((contraction_bound (p:=U.comap f) (Q:=U) rfl).trans
      ((principal_height hU).trans (by norm_num)))
  exact parameters ha hs hh (hb P hp') (hb Q hq')

theorem principal_cross (hx : x ≠ 0) {S T : Set (Ideal R)}
    (hs : S.Nonempty) (ht : T.Nonempty) (he : S ∪ T = (Ideal.span {x}).minimalPrimes) :
    ∃ W : Ideal R, W.IsPrime ∧ Near W 2 ∧
      (∃ P ∈ S, P ≤ W) ∧ (∃ Q ∈ T, Q ≤ W) := by
  obtain ⟨P,hP⟩ := hs
  obtain ⟨Q,hQ⟩ := ht
  have hr : sInf S ⊓ sInf T = (Ideal.span {x}).radical := by
    rw [← sInf_union,he,Ideal.sInf_minimalPrimes]
  have hi : x ∈ sInf S ⊓ sInf T := hr.symm ▸
    Ideal.le_radical (Ideal.subset_span (Set.mem_singleton x))
  have hf := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span {x})
  rw [← he] at hf
  obtain ⟨W,hW,hw,hnear⟩ := principal hx hi hr.le (sInf_le hP)
    (by rw [← he];exact .inl hP) (sInf_le hQ) (by rw [← he];exact .inr hQ)
  exact ⟨W,hW,hnear,finite_intersection (hf.subset Set.subset_union_left)
    (le_sup_left.trans hw),finite_intersection (hf.subset Set.subset_union_right)
    (le_sup_right.trans hw)⟩

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGSection
section


/-! # Passing the codimension bound through a prime quotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable {y : Fin n → R}

theorem Near.through (h : Near U m) {W : Ideal (R ⧸ U)} (hw : Near W n) :
    Near (W.comap (Ideal.Quotient.mk U)) (m+n) := by
  unfold Near at h hw ⊢
  rw [quotient_dim (A:=R) (p:=W.comap (Ideal.Quotient.mk U)) (Q:=W) rfl] at hw
  rw [Nat.cast_add,add_assoc]
  exact h.trans (add_le_add le_rfl hw)

theorem comap_includes (W : Ideal (R ⧸ U)) : U ≤ W.comap (Ideal.Quotient.mk U) := by
  intro x hx
  rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact zero_mem _

theorem quotient_prime [P.IsPrime] (hp : U ≤ P) : (P.map (Ideal.Quotient.mk U)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker];exact hp)

theorem comap_eq (hp : U ≤ P) : (P.map (Ideal.Quotient.mk U)).comap (Ideal.Quotient.mk U) = P := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,sup_eq_left.mpr hp]

theorem map_eqns (f : R →+* A) : equations (f ∘ y) = (equations y).map f := by
  rw [equations,equations,Set.range_comp,Ideal.map_span]

theorem split_eqns (x : R) (y : Fin n → R) :
    equations (Fin.cons x y : Fin (n+1) → R) = Ideal.span {x} ⊔ equations y := by
  simpa only [FlatCut.aug,bot_sup_eq] using FlatCut.total_cons (I:=(⊥:Ideal R)) (a:=x) (y:=y)

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

theorem quotient_data [U.IsPrime] :
    ∃ _ : IsLocalRing (R ⧸ U), Finite (ResidueField (R ⧸ U)) ∧
      IsAdicComplete (maximalIdeal (R ⧸ U)) (R ⧸ U) := by
  have hf := RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I:=U))
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  exact ⟨hl,Reduction.FiniteDVR.finite_residue hf,hc⟩

theorem near_section [U.IsPrime] (h : Near U m) (hy : equations y ≤ maximalIdeal R) :
    ∃ W : Ideal R, W.IsPrime ∧ U ≤ W ∧ equations y ≤ W ∧ Near W (m+n) := by
  obtain ⟨_,_,_⟩ := quotient_data (U:=U)
  let q := Ideal.Quotient.mk U
  have hp : U ≤ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  haveI := quotient_prime hp
  have hs : equations (q ∘ y) ≤ (maximalIdeal R).map q := by
    rw [map_eqns]
    exact Ideal.map_mono hy
  obtain ⟨W,hW,_⟩ := Ideal.exists_minimalPrimes_le hs
  haveI := hW.1.1
  refine ⟨W.comap q,inferInstance,comap_includes W,?_,h.through (near_minimal hW)⟩
  rw [← Ideal.map_le_iff_le_comap,← map_eqns]
  exact hW.1.2

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGBridge
section


/-! # Two closed sets cutting a locus defined by a finite family -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable {y : Fin n → R} {D : Ideal R}

def Covers (D I J : Ideal R) : Prop :=
  ∀ P : Ideal R, ∀ [P.IsPrime], D ≤ P → I ≤ P ∨ J ≤ P

def Exclusive (D I J : Ideal R) : Prop :=
  ∃ P : Ideal R, P.IsPrime ∧ D ≤ P ∧ I ≤ P ∧ ¬ J ≤ P

def Intersection (D I J : Ideal R) (n : ℕ) : Prop :=
  ∃ P : Ideal R, P.IsPrime ∧ D ≤ P ∧ I ≤ P ∧ J ≤ P ∧ Near P n

def Bridges (n : ℕ) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    {I J : Ideal R} {y : Fin n → R}, Covers (equations y) I J →
      Exclusive (equations y) I J → Exclusive (equations y) J I →
        Intersection (equations y) I J (n+1)

theorem Covers.restrict (h : Covers D I J) (hle : D ≤ U) : Covers U I J :=
  fun P _ hp ↦ h P (hle.trans hp)

theorem Exclusive.quotient (h : Exclusive (U ⊔ equations y) I J) :
    Exclusive (equations (Ideal.Quotient.mk U ∘ y)) (I.map (Ideal.Quotient.mk U))
      (J.map (Ideal.Quotient.mk U)) := by
  obtain ⟨P,hP,hp,hi,hj⟩ := h
  have hu := le_sup_left.trans hp
  refine ⟨_,quotient_prime hu,?_,Ideal.map_mono hi,?_⟩
  · rw [map_eqns]
    exact Ideal.map_mono (le_sup_right.trans hp)
  · rwa [Ideal.map_le_iff_le_comap,comap_eq hu]

theorem Covers.quotient (h : Covers (U ⊔ equations y) I J) :
    Covers (equations (Ideal.Quotient.mk U ∘ y)) (I.map (Ideal.Quotient.mk U))
      (J.map (Ideal.Quotient.mk U)) := by
  intro P hP hp
  rw [map_eqns,Ideal.map_le_iff_le_comap] at hp
  rw [Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap]
  exact h _ (sup_le (comap_includes _) hp)

theorem Intersection.through (hu : Near U m)
    (h : Intersection (equations (Ideal.Quotient.mk U ∘ y)) (I.map (Ideal.Quotient.mk U))
      (J.map (Ideal.Quotient.mk U)) k) :
    Intersection (U ⊔ equations y) I J (m+k) := by
  obtain ⟨P,hP,hp,hi,hj,hn⟩ := h
  rw [map_eqns,Ideal.map_le_iff_le_comap] at hp
  exact ⟨_,inferInstance,sup_le (comap_includes _) hp,Ideal.map_le_iff_le_comap.mp hi,
    Ideal.map_le_iff_le_comap.mp hj,hu.through hn⟩

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

theorem bridge_over (ih : Bridges.{u} n) (hu : U ∈ (Ideal.span {x}).minimalPrimes)
    (h : Covers (Ideal.span {x} ⊔ equations y) I J)
    (hi : Exclusive (U ⊔ equations y) I J) (hj : Exclusive (U ⊔ equations y) J I) :
    Intersection (Ideal.span {x} ⊔ equations y) I J (n+2) := by
  haveI := hu.1.1
  obtain ⟨_,_,_⟩ := quotient_data (U:=U)
  have hle := sup_le_sup hu.1.2 (le_refl (equations y))
  have hh := ih (h.restrict hle).quotient hi.quotient hj.quotient
  have hs := Intersection.through (near_principal hu) hh
  rw [show 1+(n+1)=n+2 by omega] at hs
  obtain ⟨P,hP,hp,hi,hj,hn⟩ := hs
  exact ⟨P,hP,hle.trans hp,hi,hj,hn⟩

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGInduction
section


/-! # Induction on the equations via two sets of components of the first section -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable {y : Fin n → R}

theorem locate (h : Exclusive (Ideal.span {x} ⊔ equations y) I J) :
    ∃ U ∈ (Ideal.span {x}).minimalPrimes, Exclusive (U ⊔ equations y) I J := by
  obtain ⟨P,hP,hp,hi,hj⟩ := h
  obtain ⟨U,hU,hu⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hp)
  exact ⟨U,hU,P,hP,sup_le hu (le_sup_right.trans hp),hi,hj⟩

theorem step (ih : Bridges.{u} n) : Bridges.{u} (n+1) := by
  intro R _ _ _ _ _ _ I J y
  cases y using Fin.consCases with
  | h x y =>
    rw [split_eqns]
    intro h hi hj
    by_cases hx : x = 0
    · rw [hx,Ideal.span_singleton_eq_bot.mpr rfl,bot_sup_eq] at h hi hj ⊢
      obtain ⟨P,hP,hp,hi,hj,hn⟩ := ih h hi hj
      exact ⟨P,hP,hp,hi,hj,near_mono hn (Nat.le_succ _)⟩
    let S := {U | U ∈ (Ideal.span {x}).minimalPrimes ∧ Exclusive (U ⊔ equations y) I J}
    let T := (Ideal.span {x}).minimalPrimes \ S
    have hs : S.Nonempty := by
      obtain ⟨U,hU,hu⟩ := locate hi
      exact ⟨U,hU,hu⟩
    obtain ⟨V,hV,hv⟩ := locate hj
    by_cases hh : V ∈ S
    · exact bridge_over ih hV h hh.2 hv
    have he : S ∪ T = (Ideal.span {x}).minimalPrimes := by
      ext U
      constructor
      · rintro (hu|hu) <;> exact hu.1
      · exact fun hu ↦ (em (U ∈ S)).imp id (fun hn ↦ ⟨hu,hn⟩)
    obtain ⟨W,hW,hw,⟨U,hU,hu⟩,V',hV',hv'⟩ :=
      principal_cross hx hs (show T.Nonempty from ⟨V,hV,hh⟩) he
    obtain ⟨P,hP,hp,_,_⟩ := hi
    have hy : equations y ≤ maximalIdeal R :=
      (le_sup_right.trans hp).trans (le_maximalIdeal hP.ne_top)
    obtain ⟨Z,hZ,hz,hyz,hn⟩ := near_section hw hy
    have hu' : U ⊔ equations y ≤ Z := sup_le (hu.trans hz) hyz
    have hZ' : Ideal.span {x} ⊔ equations y ≤ Z :=
      (sup_le_sup hU.1.1.2 le_rfl).trans hu'
    have hvz : V' ⊔ equations y ≤ Z := sup_le (hv'.trans hz) hyz
    by_cases hJ : J ≤ Z
    · by_cases hI : I ≤ Z
      · rw [show 2+n=n+1+1 by omega] at hn
        exact ⟨Z,hZ,hZ',hI,hJ,hn⟩
      · exact bridge_over ih hU.1 h hU.2 ⟨Z,hZ,hu',hJ,hI⟩
    · have hI := (h Z hZ').resolve_right hJ
      exact False.elim (hV'.2 ⟨hV'.1,Z,hZ,hvz,hI,hJ⟩)

theorem bridges (n : ℕ) : Bridges.{u} n := by
  induction n with
  | zero =>
    intro R _ _ _ _ _ _ I J y h hi hj
    have he : equations y = ⊥ := by simp [equations]
    obtain ⟨P,_,_,_,hp⟩ := hi
    obtain ⟨Q,_,_,_,hq⟩ := hj
    haveI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
    rcases h ⊥ he.le with hi|hj
    · exact False.elim (hq (hi.trans bot_le))
    · exact False.elim (hp (hj.trans bot_le))
  | succ n ih => exact step ih

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGCohenDimension
section



/-! # Dimension formula for complete local domains with arbitrary residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected.Unrestricted
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

section
variable [IsDomain R] [Q.IsPrime]
theorem domain_formula [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] :
    ringKrullDim R = ringKrullDim (Localization.AtPrime Q) + ringKrullDim (R ⧸ Q) := by
  obtain ⟨A,_,_,_,_,_,f,hr,hi,hf⟩ := CoefficientSubring.has_base (R:=R)
  letI := f.toAlgebra
  haveI : Module.Finite A R := hf
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hi
  haveI := (RegularAscent.normal hr).2.2
  let p := Q.comap f
  refine le_antisymm ?_ (interval Q)
  rw [BUFM.integral_dimension (S:=A) hi,reg_formula (P:=p) hr,
    quotient_dim (Q:=Q) (p:=p) rfl]
  exact add_le_add (contraction_bound (p:=p) (Q:=Q) rfl) le_rfl
end

theorem dimensions : Parameters.DimensionTheorems.{u} :=
  ⟨fun {_ _ _ m} ↦ HeightBound.height m, fun _ _ ↦ domain_formula⟩

#print axioms dimensions

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]

theorem near_minimal {y : Fin n → R} (hp : P ∈ (equations y).minimalPrimes) :
    Near P n := by
  haveI := hp.1.1
  exact (domain_formula (Q:=P)).le.trans (add_le_add (HeightBound.height _ y _ hp) le_rfl)
theorem near_principal (hp : P ∈ (Ideal.span {x}).minimalPrimes) : Near P 1 := by
  apply near_minimal (y:=fun _ ↦ x)
  rw [equations,Set.range_const]
  exact hp

end BUFM.Geometry.PrincipalConnected.Unrestricted
end

end


-- RedGCohenPrincipal
section


/-! # Principal connectedness without residue restrictions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected.Unrestricted
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]


theorem principal (hx : x ≠ 0) (hi : x ∈ I ⊓ J)
    (hr : I ⊓ J ≤ (Ideal.span {x}).radical)
    (hp : I ≤ P) (hp' : P ∈ (Ideal.span {x}).minimalPrimes)
    (hq : J ≤ Q) (hq' : Q ∈ (Ideal.span {x}).minimalPrimes) :
    ∃ W : Ideal R, W.IsPrime ∧ I ⊔ J ≤ W ∧ Near W 2 := by
  by_contra hn
  haveI := hp'.1.1
  haveI := hq'.1.1
  obtain ⟨A,_,_,_,_,_,f,ha,hf,hfin⟩ := CoefficientSubring.has_base (R:=R)
  let K := FractionRing A
  let L := FractionRing R
  letI := f.toAlgebra
  haveI : Module.Finite A R := hfin
  haveI : IsScalarTower A R L := inferInstance
  have hj : Function.Injective (algebraMap A L) := (IsFractionRing.injective R L).comp hf
  letI := (IsFractionRing.lift (K:=K) hj).toAlgebra
  haveI : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (IsFractionRing.lift_algebraMap (K:=K) hj a).symm)
  haveI : Module.Finite K L := FiniteResidueNormalization.fraction_finite (A:=A) (R:=R)
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  haveI := (RegularAscent.normal ha).2.2
  obtain ⟨s,hs,u,he⟩ := multiplier A hx
  refine no_separation A R K L hs he hi hr hp hq ?_
  intro t ht
  have hh := high_sum (A:=A) ha hf ht hn
  have hb (U : Ideal R) [U.IsPrime] (hU : U ∈ (Ideal.span {x}).minimalPrimes) :
      ¬ (I^t ⊔ J^t).comap f ≤ U.comap f :=
    hh _ ((contraction_bound (p:=U.comap f) (Q:=U) rfl).trans
      ((principal_height hU).trans (by norm_num)))
  exact parameters ha hs hh (hb P hp') (hb Q hq')

theorem principal_cross (hx : x ≠ 0) {S T : Set (Ideal R)}
    (hs : S.Nonempty) (ht : T.Nonempty) (he : S ∪ T = (Ideal.span {x}).minimalPrimes) :
    ∃ W : Ideal R, W.IsPrime ∧ Near W 2 ∧
      (∃ P ∈ S, P ≤ W) ∧ (∃ Q ∈ T, Q ≤ W) := by
  obtain ⟨P,hP⟩ := hs
  obtain ⟨Q,hQ⟩ := ht
  have hr : sInf S ⊓ sInf T = (Ideal.span {x}).radical := by
    rw [← sInf_union,he,Ideal.sInf_minimalPrimes]
  have hi : x ∈ sInf S ⊓ sInf T := hr.symm ▸
    Ideal.le_radical (Ideal.subset_span (Set.mem_singleton x))
  have hf := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span {x})
  rw [← he] at hf
  obtain ⟨W,hW,hw,hnear⟩ := principal hx hi hr.le (sInf_le hP)
    (by rw [← he];exact .inl hP) (sInf_le hQ) (by rw [← he];exact .inr hQ)
  exact ⟨W,hW,hnear,finite_intersection (hf.subset Set.subset_union_left)
    (le_sup_left.trans hw),finite_intersection (hf.subset Set.subset_union_right)
    (le_sup_right.trans hw)⟩

end BUFM.Geometry.PrincipalConnected.Unrestricted
end

end


-- RedGCohenBridge
section


/-! # Intersecting sections after prime quotients -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected.Unrestricted
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable {y : Fin n → R}
variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]

theorem quotient_data [U.IsPrime] :
    ∃ _ : IsLocalRing (R ⧸ U), IsAdicComplete (maximalIdeal (R ⧸ U)) (R ⧸ U) := by
  have hf := RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I:=U))
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  exact ⟨hl,hc⟩

theorem near_section [U.IsPrime] (h : Near U m) (hy : equations y ≤ maximalIdeal R) :
    ∃ W : Ideal R, W.IsPrime ∧ U ≤ W ∧ equations y ≤ W ∧ Near W (m+n) := by
  obtain ⟨_,_⟩ := quotient_data (U:=U)
  let q := Ideal.Quotient.mk U
  have hp : U ≤ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  haveI := quotient_prime hp
  have hs : equations (q ∘ y) ≤ (maximalIdeal R).map q := by
    rw [map_eqns]
    exact Ideal.map_mono hy
  obtain ⟨W,hW,_⟩ := Ideal.exists_minimalPrimes_le hs
  haveI := hW.1.1
  refine ⟨W.comap q,inferInstance,comap_includes W,?_,h.through (near_minimal hW)⟩
  rw [← Ideal.map_le_iff_le_comap,← map_eqns]
  exact hW.1.2

def Bridges (n : ℕ) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R]
    {I J : Ideal R} {y : Fin n → R}, Covers (equations y) I J →
      Exclusive (equations y) I J → Exclusive (equations y) J I →
        Intersection (equations y) I J (n+1)

theorem bridge_over (ih : Bridges.{u} n) (hu : U ∈ (Ideal.span {x}).minimalPrimes)
    (h : Covers (Ideal.span {x} ⊔ equations y) I J)
    (hi : Exclusive (U ⊔ equations y) I J) (hj : Exclusive (U ⊔ equations y) J I) :
    Intersection (Ideal.span {x} ⊔ equations y) I J (n+2) := by
  haveI := hu.1.1
  obtain ⟨_,_⟩ := quotient_data (U:=U)
  have hle := sup_le_sup hu.1.2 (le_refl (equations y))
  have hh := ih (h.restrict hle).quotient hi.quotient hj.quotient
  have hs := Intersection.through (near_principal hu) hh
  rw [show 1+(n+1)=n+2 by omega] at hs
  obtain ⟨P,hP,hp,hi,hj,hn⟩ := hs
  exact ⟨P,hP,hle.trans hp,hi,hj,hn⟩

end BUFM.Geometry.PrincipalConnected.Unrestricted
end

end


-- RedGCohenInduction
section


/-! # Induction on sections in a complete local domain -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected.Unrestricted
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

theorem step (ih : Bridges.{u} n) : Bridges.{u} (n+1) := by
  intro R _ _ _ _ _ I J y
  cases y using Fin.consCases with
  | h x y =>
    rw [split_eqns]
    intro h hi hj
    by_cases hx : x = 0
    · rw [hx,Ideal.span_singleton_eq_bot.mpr rfl,bot_sup_eq] at h hi hj ⊢
      obtain ⟨P,hP,hp,hi,hj,hn⟩ := ih h hi hj
      exact ⟨P,hP,hp,hi,hj,near_mono hn (Nat.le_succ _)⟩
    let S := {U | U ∈ (Ideal.span {x}).minimalPrimes ∧ Exclusive (U ⊔ equations y) I J}
    let T := (Ideal.span {x}).minimalPrimes \ S
    have hs : S.Nonempty := by
      obtain ⟨U,hU,hu⟩ := locate hi
      exact ⟨U,hU,hu⟩
    obtain ⟨V,hV,hv⟩ := locate hj
    by_cases hh : V ∈ S
    · exact bridge_over ih hV h hh.2 hv
    have he : S ∪ T = (Ideal.span {x}).minimalPrimes := by
      ext U
      constructor
      · rintro (hu|hu) <;> exact hu.1
      · exact fun hu ↦ (em (U ∈ S)).imp id (fun hn ↦ ⟨hu,hn⟩)
    obtain ⟨W,hW,hw,⟨U,hU,hu⟩,V',hV',hv'⟩ :=
      principal_cross hx hs (show T.Nonempty from ⟨V,hV,hh⟩) he
    obtain ⟨P,hP,hp,_,_⟩ := hi
    have hy : equations y ≤ maximalIdeal R :=
      (le_sup_right.trans hp).trans (le_maximalIdeal hP.ne_top)
    obtain ⟨Z,hZ,hz,hyz,hn⟩ := near_section hw hy
    have hu' : U ⊔ equations y ≤ Z := sup_le (hu.trans hz) hyz
    have hZ' : Ideal.span {x} ⊔ equations y ≤ Z :=
      (sup_le_sup hU.1.1.2 le_rfl).trans hu'
    have hvz : V' ⊔ equations y ≤ Z := sup_le (hv'.trans hz) hyz
    by_cases hJ : J ≤ Z
    · by_cases hI : I ≤ Z
      · rw [show 2+n=n+1+1 by omega] at hn
        exact ⟨Z,hZ,hZ',hI,hJ,hn⟩
      · exact bridge_over ih hU.1 h hU.2 ⟨Z,hZ,hu',hJ,hI⟩
    · have hI := (h Z hZ').resolve_right hJ
      exact False.elim (hV'.2 ⟨hV'.1,Z,hZ,hvz,hI,hJ⟩)

theorem bridges (n : ℕ) : Bridges.{u} n := by
  induction n with
  | zero =>
    intro R _ _ _ _ _ I J y h hi hj
    have he : equations y = ⊥ := by simp [equations]
    obtain ⟨P,_,_,_,hp⟩ := hi
    obtain ⟨Q,_,_,_,hq⟩ := hj
    haveI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
    rcases h ⊥ he.le with hi|hj
    · exact False.elim (hq (hi.trans bot_le))
    · exact False.elim (hp (hj.trans bot_le))
  | succ n ih => exact step ih

end BUFM.Geometry.PrincipalConnected.Unrestricted
end

end


-- RedGCohenConnected
section



/-! # The unrestricted connectedness input -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected.Unrestricted
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open _root_.BUFM.Geometry.Parameters
variable {A R : Type u} [CommRing A] [CommRing R]
  {I J P Q U V : Ideal R} {x : R} {m n k : ℕ}

variable [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]


theorem intersection {y : Fin n → R} {S T : Set (Ideal R)} (hs : S.Nonempty)
    (ht : T.Nonempty) (he : S ∪ T = (equations y).minimalPrimes) :
    Intersection (equations y) (sInf S) (sInf T) (n+1) := by
  obtain ⟨P,hP⟩ := hs
  obtain ⟨Q,hQ⟩ := ht
  have hp : P ∈ (equations y).minimalPrimes := he ▸ (show P ∈ S ∪ T from .inl hP)
  have hq : Q ∈ (equations y).minimalPrimes := he ▸ (show Q ∈ S ∪ T from .inr hQ)
  by_cases ht' : sInf T ≤ P
  · exact ⟨P,hp.1.1,hp.1.2,sInf_le hP,ht',near_mono (near_minimal hp) (Nat.le_succ n)⟩
  by_cases hs' : sInf S ≤ Q
  · exact ⟨Q,hq.1.1,hq.1.2,hs',sInf_le hQ,near_mono (near_minimal hq) (Nat.le_succ n)⟩
  refine bridges n ?_ ⟨P,hp.1.1,hp.1.2,sInf_le hP,ht'⟩ ⟨Q,hq.1.1,hq.1.2,sInf_le hQ,hs'⟩
  intro U hU hu
  obtain ⟨V,hV,hv⟩ := Ideal.exists_minimalPrimes_le hu
  rw [← he] at hV
  exact hV.imp (fun h ↦ (sInf_le h).trans hv) (fun h ↦ (sInf_le h).trans hv)

theorem connected {d : ℕ} (y : Fin n → R) (_ : equations y ≠ ⊤) (hd : ringKrullDim R = d)
    (S T : Set (Ideal R)) (hs : S.Nonempty) (ht : T.Nonempty)
    (he : S ∪ T = (equations y).minimalPrimes) :
    ∃ Q : Ideal R, Q.IsPrime ∧ sInf S ⊔ sInf T ≤ Q ∧
      ∃ c : ℕ, ringKrullDim (R ⧸ Q) = c ∧ d ≤ c+n+1 := by
  obtain ⟨Q,hQ,_,hs,ht,hn⟩ := intersection hs ht he
  obtain ⟨_,_⟩ := quotient_data (U:=Q)
  obtain ⟨c,hc⟩ := HeightBound.finite_dimension (R:=R ⧸ Q)
  refine ⟨Q,hQ,sup_le hs ht,c,hc,?_⟩
  unfold Near at hn
  rw [hd,hc,← Nat.cast_add,Nat.cast_le] at hn
  omega

theorem all : Geometry.Connectedness.{u} :=
  fun y hy hd S T hs ht he ↦ connected y hy hd S T hs ht he

#print axioms all

end BUFM.Geometry.PrincipalConnected.Unrestricted
end

end


-- RedGSeriesRefinement
section

/-! # Finite-index coefficient fields separate fractions of series -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open MvPowerSeries
attribute [local instance] seriesDomain seriesClosed series_char
variable {σ : Type u} [Fintype σ] [Fact p.Prime] [CharP k p]
    {b : MvPowerSeries σ k →+* K} (hb : Function.Injective b)

theorem power_coefficients (p : ℕ) [Fact p.Prime] [CharP k p] (x : MvPowerSeries σ k) :
    ∃ y : MvPowerSeries σ (frobenius k p).fieldRange,
      subseries (frobenius k p).fieldRange y = x^p := by
  apply series_lift
  intro d
  have he := DFunLike.congr_fun (varMap_right σ k p) x
  rw [RingHom.comp_apply,frobenius_def] at he
  rw [← he,coeff_map]
  exact ⟨⟨_,⟨_,rfl⟩⟩,rfl⟩

include hb

theorem coefficients_power (p : ℕ) [Fact p.Prime] [CharP k p] (x : MvPowerSeries σ k) :
    b x ^ p ∈ coefficients hb (frobenius k p).fieldRange := by
  obtain ⟨y,hy⟩ := power_coefficients p x
  rw [← map_pow,← hy]
  exact image_mem (coefficients_injective hb _) y

theorem coefficients_detect {D : Subfield k} (hd : (frobenius k p).fieldRange ≤ D)
    {w : MvPowerSeries σ k} (hw : b w ∈ coefficients hb D) :
    ∀ d, coeff k d w ∈ D := by
  obtain ⟨z,hz⟩ := power_coefficients p w
  obtain ⟨y,hy⟩ := series_lift (x:=subseries (frobenius k p).fieldRange z) (f:=D.subtype)
    (fun d ↦ ⟨⟨_,hd (subseries_coeff _ z d)⟩,rfl⟩)
  have he : (b.comp (subseries D)) y = b w ^ p := by
    rw [RingHom.comp_apply,subseries,hy,hz,map_pow]
  obtain ⟨t,ht⟩ := image_power (coefficients_injective hb D) hw
    (Fact.out : p.Prime).pos he
  rw [← hb ht]
  exact subseries_coeff D t

theorem clear_fraction {H : Subfield k} {z : K} (hz : z ∈ coefficients hb H)
    (hn : z ∉ coefficients hb (frobenius k p).fieldRange) :
    ∃ w : MvPowerSeries σ k, b w ∉ coefficients hb (frobenius k p).fieldRange ∧
      ∀ D, Large p D → z ∈ coefficients hb D → b w ∈ coefficients hb D := by
  obtain ⟨s,t,ht,rfl⟩ := image_div (coefficients_injective hb H) hz
  let x := subseries H s
  let y := subseries H t
  let w := x * y ^ (p - 1)
  change b y ≠ 0 at ht
  have he : b w = b x / b y * b y ^ p := by
    change b (x * y ^ (p - 1)) = _
    rw [map_mul,map_pow]
    conv_rhs => rhs; rw [← Nat.sub_add_cancel (Fact.out : p.Prime).pos,pow_succ']
    rw [← mul_assoc,div_mul_cancel₀ _ ht]
  refine ⟨w,fun hw ↦ hn ?_,fun D hd h ↦ ?_⟩
  · rw [he] at hw
    have h := (coefficients hb (frobenius k p).fieldRange).div_mem hw (coefficients_power hb p y)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero p ht)] at h
    exact h
  rw [he]
  exact (coefficients hb D).mul_mem h (coefficients_mono hb hd.1 (coefficients_power hb p y))

theorem refine_fraction (H : Subfield k) (hh : Large p H) (z : K)
    (hz : z ∉ coefficients hb (frobenius k p).fieldRange) :
    ∃ D ≤ H, Large p D ∧ z ∉ coefficients hb D := by
  by_cases h : z ∈ coefficients hb H
  case neg => exact ⟨H,le_rfl,hh,h⟩
  obtain ⟨w,hw,he⟩ := clear_fraction hb h hz
  have hn : ¬ ∀ d, coeff k d w ∈ (frobenius k p).fieldRange := by
    intro hs
    obtain ⟨t,ht⟩ := series_lift (x:=w) (f:=(frobenius k p).fieldRange.subtype)
      (fun d ↦ ⟨⟨_,hs d⟩,rfl⟩)
    apply hw
    rw [← ht]
    exact image_mem (coefficients_injective hb _) t
  push_neg at hn
  obtain ⟨d,hd⟩ := hn
  obtain ⟨D,hD,hD',hnot⟩ := large_refine hh hd
  exact ⟨D,hD,hD',fun h' ↦ hnot (coefficients_detect hb hD'.1 (he D hD' h') d)⟩

end BUFM.Geometry.Arbitrary
end


end


-- RedGSelectFactors
section

/-! # A Frobenius factor tailored to a given finite extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open MvPowerSeries FiniteResidueNormalization
attribute [local instance] seriesDomain seriesClosed series_char
variable {σ : Type u} [Fintype σ] [Fact p.Prime] [CharP k p]
    {L E : Type u} [Field L] [Field E] {ι : Type*} [Fintype ι]

theorem large_top (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Large p (⊤ : Subfield k) := by
  refine ⟨le_top,finite_algebraMap_iff.mp ?_⟩
  exact RingHom.Finite.of_surjective _ (fun x ↦ ⟨⟨x,by trivial⟩,rfl⟩)

def pCoeff {H : Subfield k} (hp : (frobenius k p).fieldRange ≤ H) : k →+* H :=
  (frobenius k p).codRestrict H (fun x ↦ hp ⟨x,rfl⟩)

theorem subseries_comp {H : Subfield k} (hp : (frobenius k p).fieldRange ≤ H) :
    (subseries (σ:=σ) H).comp (MvPowerSeries.map σ (pCoeff hp)) =
      MvPowerSeries.map σ (frobenius k p) := by
  rw [subseries,← map_comp];rfl

theorem coefficients_base {b : MvPowerSeries σ k →+* L} (hb : Function.Injective b) :
    coefficients hb (frobenius k p).fieldRange =
      (extend (f:=b.comp (MvPowerSeries.map σ (frobenius k p)))
        (hb.comp (map_injective (frobenius_inj k p)))).fieldRange := by
  let H := (frobenius k p).fieldRange
  apply le_antisymm
  · apply image_interchange
    intro y
    obtain ⟨x,hx⟩ := series_lift (x:=subseries H y) (f:=frobenius k p)
      (fun d ↦ subseries_coeff H y d)
    exact ⟨x,congrArg b hx⟩
  apply image_interchange
  intro x
  exact ⟨MvPowerSeries.map σ (pCoeff (p:=p) (k:=k) le_rfl) x,
    congrArg b (DFunLike.congr_fun (subseries_comp (σ:=σ) (p:=p) (k:=k) le_rfl) x)⟩

theorem independent_image [Algebra K E] {v : ι → E}
    (hv : LinearIndependent K v) (t : E →+* L) :
    IndependentOver (t.comp (algebraMap K E)).fieldRange (t ∘ v) Finset.univ := by
  intro a ha he i _
  choose c hc using fun i ↦ RingHom.mem_fieldRange.mp (ha i (Finset.mem_univ _))
  have hc' : ∑ j, c j • v j = 0 := by
    apply t.injective
    simp only [map_sum,Algebra.smul_def,map_mul,map_zero]
    simpa only [← hc,RingHom.comp_apply,Function.comp_apply] using he
  rw [← hc,Fintype.linearIndependent_iff.mp hv c hc' i,map_zero]

theorem factors [Algebra (MvPowerSeries σ k) K] [IsFractionRing (MvPowerSeries σ k) K]
    [Algebra K E] {v : ι → E} (hv : LinearIndependent K v)
    (t : E →+* L) (j : K →+* L)
    (he : ∀ x : K, t (algebraMap K E x) = j (x ^ p)) :
    ∃ (H : Subfield k) (f : k →+* H) (g : MvPowerSeries σ H →+* MvPowerSeries σ k)
      (hi : Function.Injective g),
      g.Finite ∧ g.comp (MvPowerSeries.map σ f) = frobenius (MvPowerSeries σ k) p ∧
      IndependentOver (extend (f:=(j.comp (algebraMap _ K)).comp g)
        ((j.injective.comp (IsFractionRing.injective _ K)).comp hi)).fieldRange
          (t ∘ v) Finset.univ := by
  let A := MvPowerSeries σ k
  let a := j.comp (algebraMap A K)
  have ha : Function.Injective a := j.injective.comp (IsFractionRing.injective _ _)
  let b := a.comp (varMap σ k p)
  have hb : Function.Injective b := ha.comp (varMap_injective σ k p)
  have hd : coefficients hb (frobenius k p).fieldRange =
      (t.comp (algebraMap K E)).fieldRange := by
    rw [coefficients_base]
    apply image_identification
    intro x
    change t (algebraMap K E (algebraMap A K x)) =
      j (algebraMap A K (varMap σ k p (MvPowerSeries.map σ (frobenius k p) x)))
    rw [he,← map_pow]
    exact congrArg (j ∘ algebraMap A K) (DFunLike.congr_fun (varMap_left σ k p) x).symm
  have hind : IndependentOver (coefficients hb (frobenius k p).fieldRange)
      (t ∘ v) Finset.univ := hd.symm ▸ independent_image hv t
  obtain ⟨H,_,hH,hI⟩ := refine_independence (Large p) (coefficients hb)
    (coefficients_mono hb) (refine_fraction hb) hind (large_top k p)
  refine ⟨H,pCoeff hH.1,(varMap σ k p).comp (subseries H),
    (varMap_injective σ k p).comp (subseries_injective H),
    (varMap_finite σ k p).comp (subseries_finite H hH.2),?_,hI⟩
  rw [RingHom.comp_assoc,subseries_comp,varMap_left]

end BUFM.Geometry.Arbitrary
end


end


-- RedGLinearApproximation
section

/-! # A flatness criterion by approximation with linear maps -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing B] {f : A →+* B}

def Approximation (f : A →+* B) : Prop :=
  ∀ (n : ℕ) (s : Finset B), ∃ (I : Type u) (_ : Fintype I) (t : I → B) (l : I → B →+ A),
    (∀ i a x, l i (f a * x) = a * l i x) ∧
    ∀ x ∈ s, x - ∑ i, t i * f (l i x) ∈ maximalIdeal B ^ n

theorem closed_vectors [IsNoetherianRing B] {x : Fin n → B}
    (V : Submodule B (Fin n → B))
    (h : ∀ m : ℕ, ∃ y ∈ V, ∀ i, x i - y i ∈ maximalIdeal B ^ m) : x ∈ V := by
  apply (Submodule.Quotient.mk_eq_zero V).mp
  change V.mkQ x = 0
  apply IsHausdorff.haus' (I:=maximalIdeal B)
  intro m
  obtain ⟨y,hy,he⟩ := h m
  have hv : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
  rw [SModEq.sub_mem,← hv,← map_sub]
  have he' : x-y = ∑ i, (x i - y i) • (Pi.single i 1 : Fin n → B) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he',map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem_smul (he i) Submodule.mem_top

theorem Approximation.flat [IsNoetherianRing A] [IsNoetherianRing B]
    (h : Approximation f) : Flat f := by
  letI := f.toAlgebra
  change Module.Flat A B
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a x he
  let q := Fintype.linearCombination A a
  have hq (w : Fin n → A) : q w = ∑ i, a i * w i := by
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  obtain ⟨m,v,hv⟩ := SeriesFibres.generators (A:=A) (M:=LinearMap.ker q)
  let r := fun j i ↦ f ((v j).val i)
  let V := Submodule.span B (Set.range r)
  have mem (w : Fin n → A) (hw : ∑ i, a i * w i = 0) :
      (fun i ↦ f (w i)) ∈ V := by
    obtain ⟨c,hc⟩ := hv ⟨w,by rwa [LinearMap.mem_ker,hq]⟩
    apply (Submodule.mem_span_range_iff_exists_fun B).mpr
    refine ⟨fun j ↦ f (c j),?_⟩
    funext i
    have hh := congrFun (congrArg (LinearMap.ker q).subtype hc) i
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    change ∑ j, c j * (v j).val i = w i at hh
    simp only [r,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hh,map_sum,map_mul]
  have hx : x ∈ V := by
    apply closed_vectors
    intro d
    obtain ⟨I,_,t,l,hl,hx⟩ := h d (Finset.univ.image x)
    have hw (j : I) : ∑ i, a i * l j (x i) = 0 := by
      change ∑ i, f (a i) * x i = 0 at he
      simpa only [map_sum,hl,map_zero] using congrArg (l j) he
    refine ⟨∑ j, t j • (fun i ↦ f (l j (x i))),V.sum_mem
      (fun j _ ↦ V.smul_mem _ (mem _ (hw j))),?_⟩
    intro i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      hx (x i) (Finset.mem_image_of_mem x (Finset.mem_univ _))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hx
  refine ⟨m,fun i j ↦ (v j).val i,c,fun i ↦ ?_,fun j ↦ ?_⟩
  · have hh := congrFun hc i
    simp only [r,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    change x i = ∑ j, f ((v j).val i) * c j
    exact hh.symm.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [← hq]
  exact (v j).property

end BUFM.Geometry.Arbitrary
end


end


-- RedGSeriesApproximation
section

/-! # Linear approximation persists under adjoining finitely many series variables -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open MvPowerSeries

theorem approximation_field (f : k →+* K) : Approximation f := by
  letI := f.toAlgebra
  let b := Module.Free.chooseBasis k K
  intro n s
  let t := s.biUnion (fun x ↦ (b.repr x).support)
  refine ⟨t,inferInstance,fun i ↦ b i.val,fun i ↦ (b.coord i.val).toAddMonoidHom,?_,?_⟩
  · intro i a x
    exact (b.coord i.val).map_smul a x
  intro x hx
  have ht : (b.repr x).support ⊆ t := fun i hi ↦ Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
  have he : ∑ i : t, b i.val * f ((b.coord i.val).toAddMonoidHom x) = x := by
    have h := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_subset ht] at h
    · refine Eq.trans ?_ h
      refine Eq.trans ?_ (Finset.sum_attach t (fun j ↦ (b.repr x) j • b j))
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · intro i _ hi
      rw [not_not.mp (mt Finsupp.mem_support_iff.mpr hi),zero_smul]
  rw [he,sub_self]
  exact Ideal.zero_mem _

variable {σ : Type u} {f : A →+* B}

def coefficientTest (l : B →+ A) : MvPowerSeries σ B →+ MvPowerSeries σ A where
  toFun x d := l (coeff B d x)
  map_zero' := MvPowerSeries.ext fun d ↦ by
    change l (coeff B d 0) = coeff A d 0
    rw [map_zero,map_zero,map_zero]
  map_add' x y := MvPowerSeries.ext fun d ↦ by
    rw [map_add]
    change l (coeff B d (x+y)) = l (coeff B d x) + l (coeff B d y)
    rw [map_add,map_add]

theorem coefficientTest_coeff (l : B →+ A) (x : MvPowerSeries σ B) (d : σ →₀ ℕ) :
    coeff A d (coefficientTest l x) = l (coeff B d x) := rfl

theorem coefficientTest_mul (l : B →+ A) (h : ∀ a x, l (f a * x) = a * l x)
    (a : MvPowerSeries σ A) (x : MvPowerSeries σ B) :
    coefficientTest l (MvPowerSeries.map σ f a * x) = a * coefficientTest l x := by
  apply MvPowerSeries.ext
  intro d
  simp only [coefficientTest_coeff,coeff_mul,coeff_map,map_sum,h]

theorem Approximation.series [IsLocalRing B] [Fintype σ] (h : Approximation f) :
    Approximation (MvPowerSeries.map σ f) := by
  intro n s
  let D := (Finsupp.finite_of_degree_le (σ:=σ) n).toFinset
  let u := s.biUnion fun x ↦ D.image (fun d ↦ coeff B d x)
  obtain ⟨I,_,t,l,hl,hu⟩ := h n u
  refine ⟨I,inferInstance,fun i ↦ C σ B (t i),fun i ↦ coefficientTest (l i),
    fun i ↦ coefficientTest_mul (l i) (hl i),?_⟩
  intro x hx
  rw [Series.Filtration.ideal_order]
  intro d
  by_cases hd : d.degree ≤ n
  · have hd' : d ∈ D := Set.Finite.mem_toFinset _ |>.mpr hd
    have h' := hu (coeff B d x) (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image.mpr ⟨d,hd',rfl⟩⟩)
    simp only [map_sub,map_sum,coeff_C_mul,coeff_map,coefficientTest_coeff]
    exact Ideal.pow_le_pow_right (Nat.sub_le _ _) h'
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd),pow_zero,Ideal.one_eq_top]
  trivial

theorem map_local [IsLocalHom f] : IsLocalHom (MvPowerSeries.map σ f) := by
  constructor
  intro x hx
  rw [isUnit_iff_constantCoeff]
  apply (inferInstanceAs (IsLocalHom f)).map_nonunit (constantCoeff σ A x)
  rwa [isUnit_iff_constantCoeff,constantCoeff_map] at hx

end BUFM.Geometry.Arbitrary
end


end


-- RedGPureFieldSpan
section

/-! # Scalar extension of a finite field basis through a height-one purely inseparable ring map -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped nonZeroDivisors
variable {V : Type u} [CommRing V] [IsDomain A] [IsDomain B]
    {E L : Type u} [Field E] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    {f : A →+* B} {j : B →+* V} {i : E →+* V} {r : B →+* L} {t : E →+* L}
    {ι : Type*} [Fintype ι] {v : Basis ι K E}

theorem extend_pure (h : Pushout f ((algebraMap K E).comp (algebraMap A K)) j i)
    (hf : Function.Injective f) (hp : 0 < p) (hp' : ∀ b, ∃ a, f a = b ^ p) :
    ∃ (u : FractionRing B →+* V) (s : K →+* FractionRing B),
      (∀ b, u (algebraMap B _ b) = j b) ∧ (∀ x, u (s x) = i (algebraMap K E x)) := by
  let a := (algebraMap K E).comp (algebraMap A K)
  have ha : Function.Injective a :=
    (algebraMap K E).injective.comp (IsFractionRing.injective _ _)
  have hu (x : B⁰) : IsUnit (j x) := by
    obtain ⟨y,hy⟩ := hp' x
    have hy' : a y ≠ 0 := by
      intro he
      have h0 := ha (he.trans (map_zero a).symm)
      exact pow_ne_zero p (nonZeroDivisors.ne_zero x.property)
        (hy.symm.trans (by rw [h0,map_zero]))
    apply (isUnit_pow_iff hp.ne').mp
    rw [← map_pow,← hy,h.comm]
    exact (isUnit_iff_ne_zero.mpr hy').map i
  let u : FractionRing B →+* V := IsLocalization.lift hu
  let g := (algebraMap B (FractionRing B)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective _ _).comp hf
  let s : K →+* FractionRing B := IsFractionRing.lift hg
  have he : u.comp s = i.comp (algebraMap K E) := by
    apply IsLocalization.ringHom_ext A⁰
    apply RingHom.ext
    intro x
    change u (s (algebraMap A K x)) = i (a x)
    rw [show s (algebraMap A K x) = algebraMap B _ (f x) from
      IsFractionRing.lift_algebraMap (K:=K) hg x]
    exact (IsLocalization.lift_eq hu (S:=FractionRing B) (f x)).trans (h.comm x)
  exact ⟨u,s,fun b ↦ IsLocalization.lift_eq hu b,fun x ↦ DFunLike.congr_fun he x⟩

theorem pure_span (v : Basis ι K E)
    (h : Pushout f ((algebraMap K E).comp (algebraMap A K)) j i)
    {u : FractionRing B →+* V} {s : K →+* FractionRing B}
    (hu : ∀ b, u (algebraMap B _ b) = j b)
    (hs : ∀ x, u (s x) = i (algebraMap K E x)) (x : V) :
    ∃ c : ι → FractionRing B, ∑ d, u (c d) * i (v d) = x := by
  refine RegularAscent.induction h (C:=fun x ↦
    ∃ c : ι → FractionRing B, ∑ d, u (c d) * i (v d) = x) ?_ ?_ ?_ x
  · exact ⟨0,by simp⟩
  · intro b z
    refine ⟨fun d ↦ algebraMap B _ b * s (v.repr z d),?_⟩
    refine Eq.trans ?_ (congrArg (fun z ↦ j b * i z) (v.sum_repr z))
    simp only [Algebra.smul_def,map_sum,map_mul,hu,hs,Finset.mul_sum,mul_assoc]
  rintro x y ⟨c,rfl⟩ ⟨d,rfl⟩
  exact ⟨fun a ↦ c a + d a,by simp only [map_add,add_mul,Finset.sum_add_distrib]⟩

end BUFM.Geometry.Arbitrary
end


end


-- RedGPureFieldPushout
section

/-! # Identifying the intermediate pushout as a field by independence -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped nonZeroDivisors
variable {V : Type u} [CommRing V] [IsDomain A] [IsDomain B]
    {E L : Type u} [Field E] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    {f : A →+* B} {j : B →+* V} {i : E →+* V} {r : B →+* L} {t : E →+* L}
    {ι : Type*} [Fintype ι] {v : Basis ι K E}

theorem pure_injective (h : Pushout f ((algebraMap K E).comp (algebraMap A K)) j i)
    (hf : Function.Injective f) (hp : 0 < p) (hp' : ∀ b, ∃ a, f a = b ^ p)
    (hr : Function.Injective r)
    (hind : IndependentOver (extend hr).fieldRange (t ∘ v) Finset.univ)
    (q : V →+* L) (hq : ∀ b, q (j b) = r b) (ht : ∀ z, q (i z) = t z) :
    Function.Injective q := by
  obtain ⟨u,s,hu,hs⟩ := extend_pure h hf hp hp'
  have he : q.comp u = extend hr := by
    apply IsLocalization.ringHom_ext B⁰
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,hu,hq,extend_map]
  apply (injective_iff_map_eq_zero q).mpr
  intro x hx
  obtain ⟨c,rfl⟩ := pure_span v h hu hs x
  simp only [map_sum,map_mul,ht] at hx
  have hc (d : ι) : q (u (c d)) ∈ (extend hr).fieldRange :=
    ⟨c d,DFunLike.congr_fun he.symm _⟩
  have hz := hind (fun d ↦ q (u (c d))) (fun d _ ↦ hc d) hx
  apply Finset.sum_eq_zero
  intro d hd
  have hd' : c d = 0 := (q.comp u).injective
    ((hz d hd).trans (map_zero _).symm)
  rw [hd',map_zero,zero_mul]

theorem pure_field [Fact p.Prime] [CharP E p]
    (h : Pushout f ((algebraMap K E).comp (algebraMap A K)) j i)
    (hp' : ∀ b, ∃ a, f a = b ^ p) {q : V →+* L} (hq : Function.Injective q) :
    IsField V := by
  haveI := Function.Injective.isDomain q hq
  haveI := charP_of_injective_ringHom i.injective p
  have hp (x : V) : ∃ z, i z = x ^ p := by
    refine RegularAscent.induction h (C:=fun x ↦ ∃ z, i z = x ^ p) ?_ ?_ ?_ x
    · exact ⟨0,by rw [map_zero,zero_pow (Fact.out : p.Prime).ne_zero]⟩
    · intro b y
      obtain ⟨a,ha⟩ := hp' b
      refine ⟨((algebraMap K E).comp (algebraMap A K)) a * y ^ p,?_⟩
      rw [map_mul,← h.comm,ha,map_pow,map_pow,mul_pow]
    rintro x y ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z+w,by rw [map_add,hz,hw,add_pow_char]⟩
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := hp x
  have ht : z ≠ 0 := fun he ↦ pow_ne_zero p hx (hz.symm.trans (by rw [he,map_zero]))
  have hu : IsUnit x := (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    (hz ▸ (isUnit_iff_ne_zero.mpr ht).map i)
  exact hu.exists_right_inv

theorem intermediate_pushout [Fact p.Prime] [CharP E p]
    (hf : Function.Injective f) (hp' : ∀ b, ∃ a, f a = b ^ p)
    (hr : Function.Injective r)
    (hind : IndependentOver (extend hr).fieldRange (t ∘ v) Finset.univ)
    (he : ∀ a, r (f a) = t (((algebraMap K E).comp (algebraMap A K)) a)) :
    ∃ (F : Type u) (_ : Field F) (j : B →+* F) (i : E →+* F) (q : F →+* L),
      Pushout f ((algebraMap K E).comp (algebraMap A K)) j i ∧ q.comp j = r := by
  obtain ⟨V,_,j,i,h⟩ := Fibres.exists_pushout f ((algebraMap K E).comp (algebraMap A K))
  obtain ⟨q,⟨hq,ht⟩,_⟩ := h.univ r t he
  have hi := pure_injective h hf (Fact.out : p.Prime).pos hp' hr hind q hq ht
  exact ⟨V,(pure_field h hp' hi).toField,j,i,q,h,RingHom.ext hq⟩

end BUFM.Geometry.Arbitrary
end


end
