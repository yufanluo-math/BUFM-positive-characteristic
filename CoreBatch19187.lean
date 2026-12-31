import CoreBatch19170
import CoreBatch10653
import CoreBatch10362
import CoreBatch10565
import CoreBatch10685
import CoreBatch10004
import CoreBatch10683
import CoreBatch10662
import CoreBatch16108
import CoreBatch16104
import CoreBatch10413


-- RedPExtras
section




/-! # Disjointness from extra local tests of prescribed degree divisibility -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

/-- At almost every prime there is a local point over a finite Galois extension
whose degree avoids the specified divisor. -/
def SparseDegrees (K A : Type u) [Field K] [NumberField K] [CommRing A] [Algebra K A] : Prop :=
  ∀ n : ℕ, 1 < n → ∃ T : Set (Place K), T.Finite ∧ ∀ v ∉ T,
    ∃ E : IntermediateField (actual v).F (actual v).C,
      FiniteDimensional (actual v).F E ∧ IsGalois (actual v).F E ∧
      ¬ n ∣ finrank (actual v).F E ∧ Nonempty (A →ₐ[K] E)

variable {S : Set (Place K)}

theorem extras (c : Chebotarev K) (hS : S.Finite) (H : AlgebraicField K)
    [FiniteDimensional K H] [IsGalois K H] (a : SparseDegrees K A) (x : ι → A) :
    ∃ (J : Type u) (_ : Finite J) (f : J → Place K)
      (V : ∀ i, OpenCondition (actual (f i)) A x), Injective f ∧
      (∀ i, f i ∉ S) ∧
      ∀ (D : AlgebraicField K) [NumberField D] [IsGalois K D] (P : A →ₐ[K] D),
        (∀ i, AtOnePlace (V i) P) → D ⊓ H = ⊥ := by
  haveI := top_group (K:=K)
  let q : GK K →* (H ≃ₐ[K] H) := AlgEquiv.restrictNormalHom H
  have key : q.ker = H.fixingSubgroup := H.restrictNormalHom_ker
  have hq : IsLocallyConstant q := Marked.lc_of_open (by
    rw [key]; exact (isOpen_iff_finite H).mpr inferInstance)
  have sq : Surjective q := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  let J := (H ≃ₐ[K] H) × {n : Fin (Nat.card (H ≃ₐ[K] H) + 1) // 1 < n.val}
  let ok (i : J) (v : Place K) := v ∉ S ∧ (∃ z : Frobenius K, z.v = v ∧ q z.φ = i.1) ∧
    ∃ Y : OpenCondition (actual v) A x, ¬ i.2.val.val ∣ finrank (actual v).F Y.E
  have many (i : J) (U : Set (Place K)) (hu : U.Finite) : ∃ v, v ∉ U ∧ ok i v := by
    obtain ⟨T,hT,t⟩ := a i.2.val.val i.2.property
    obtain ⟨b,hb⟩ := sq i.1
    obtain ⟨z,hz,_,_,he⟩ := c.at_element q hq b ((hu.union hS).union hT) (Set.finite_empty)
    obtain ⟨Y,f,g,nd,⟨P⟩⟩ := t z.v (fun e ↦ hz (.inr e))
    exact ⟨z.v,fun e ↦ hz (.inl (.inl e)),fun e ↦ hz (.inl (.inr e)),
      ⟨z,rfl,he.trans hb⟩,⟨Y,f,g,Set.univ,isOpen_univ,fun _ _ _ ↦ Set.mem_univ _,⟨P,Set.mem_univ _⟩⟩,
      nd⟩
  obtain ⟨f,hf,ht⟩ := distinct ok many
  choose Y hY using fun i ↦ (ht i).2.2
  refine ⟨J,inferInstance,f,Y,hf,fun i ↦ (ht i).1,fun D _ _ P h ↦ disjoint_powers H D ?_⟩
  intro b n hn le
  let i : J := (b,⟨⟨n,Nat.lt_succ_of_le le⟩,hn⟩)
  obtain ⟨z,hz,he⟩ := (ht i).2.1
  have hw : Above z.w (f i) := hz ▸ z.frob.1
  exact ⟨z.φ,_,he,hY i,power_place D P (h i) hw (frob_decomp z.frob)⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPLabels
section


/-! # Reindexing open conditions by distinct places -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem labels {X J : Type u} (f : J → X) (hf : Injective f) (D : X → Type u)
    (Y : ∀ j, D (f j)) :
    ∃ V : ∀ x : Set.range f, D x.val, ∀ j, V ⟨f j,Set.mem_range_self j⟩ = Y j := by
  choose g hg using fun x : Set.range f ↦ x.property
  have t (i j : J) (h : f i = f j) : (h ▸ Y i : D (f j)) = Y j := by
    obtain rfl := hf h
    rfl
  refine ⟨fun x ↦ (hg x) ▸ Y (g x),fun j ↦ ?_⟩
  exact t _ j (hg ⟨f j,Set.mem_range_self j⟩)

theorem add_labels {x : ι → A} (S : Set (Place K)) (U : ∀ v : S, OpenCondition (actual v.val) A x)
    {J : Type u} (f : J → Place K) (V : ∀ j, OpenCondition (actual (f j)) A x)
    (h : Injective f) (e : ∀ j, f j ∉ S) :
    ∃ (T : Set (Place K)) (W : ∀ t : T, OpenCondition (actual t.val) A x),
      (S.Finite → Finite J → T.Finite) ∧
      ∀ (D : AlgebraicField K) [NumberField D] (P : A →ₐ[K] D),
        (∀ t, AtOnePlace (W t) P) → (∀ v, AtOnePlace (U v) P) ∧ (∀ j, AtOnePlace (V j) P) := by
  let g : S ⊕ J → Place K := Sum.elim Subtype.val f
  have hg : Injective g := by
    rintro (a|i) (b|j) t
    · exact congrArg Sum.inl (Subtype.ext t)
    · exact (e j ((show a.val = f j from t) ▸ a.property)).elim
    · exact (e i ((show f i = b.val from t).symm ▸ b.property)).elim
    · exact congrArg Sum.inr (h t)
  let Y : ∀ i, OpenCondition (actual (g i)) A x := fun i ↦
    match i with
    | .inl a => U a
    | .inr j => V j
  obtain ⟨W,hW⟩ := labels g hg (fun v ↦ OpenCondition (actual v) A x) Y
  refine ⟨Set.range g,W,fun hS hJ ↦ ?_,fun D _ P H ↦ ?_⟩
  · haveI := hS.to_subtype
    exact Set.finite_range _
  have r (i) : AtOnePlace (Y i) P := by rw [← hW];exact H _
  exact ⟨fun a ↦ r (.inl a),fun j ↦ r (.inr j)⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPDegree
section



/-! # Avoidance via auxiliary prescribed extensions with varying local degrees -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

def LocalDegrees.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) →
    (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
      SparseDegrees K A

theorem avoid_via_degrees
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (R : LocalDegrees.{u}) (M : WithoutAvoidance.{u}) : OneApproximation.{u} := by
  intro K _ _ rK A _ _ sA gA rA ι _ x hx S hS U H fH gH
  obtain ⟨J,hJ,f,V,hf,hv,d⟩ := extras (c K).quotients hS H (R K rK A sA gA rA) x
  obtain ⟨T,W,hT,w⟩ := add_labels S U f V hf hv
  obtain ⟨D,fD,gD,P,rD,u⟩ := M K rK A sA gA rA ι x hx T (hT hS hJ) W
  letI := NumberField.of_module_finite K D
  obtain ⟨m,t⟩ := w D P u
  exact ⟨D,fD,gD,P,rD,d D P t,m⟩

theorem one_of_degrees_split
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (R : LocalDegrees.{u}) (M : SplitWithoutAvoidance.{u}) : OneApproximation.{u} :=
  avoid_via_degrees c R (weak_prescription (Grunwald.solubleOne c) M)



end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPRealize
section




/-! # Realizing finite local points inside the chosen closure -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

open IsLocalRing Polynomial Plane
open scoped Polynomial

variable {v : Place K}

def Accepts (A : Type u) [CommRing A] [Algebra K A] (f : K[X][X]) (δ : K[X]) : Prop :=
  ∀ (D : Type u) [Field D] [Algebra K D] (x y : D),
    atPt (algebraMap K D) x y f = 0 → δ.eval₂ (algebraMap K D) x ≠ 0 → Nonempty (A →ₐ[K] D)

def HasDegree (D : LocalClosure v) (A : Type u) [CommRing A] [Algebra K A] (n : ℕ) : Prop :=
  ∃ E : IntermediateField D.F D.C,
    FiniteDimensional D.F E ∧ IsGalois D.F E ∧ ¬ n ∣ finrank D.F E ∧ Nonempty (A →ₐ[K] E)

theorem realize (D : LocalClosure v) (T : Type u) [Field T] [Algebra D.F T]
    [FiniteDimensional D.F T] [IsGalois D.F T]
    {f : K[X][X]} {δ : K[X]} (a : Accepts A f δ) {n : ℕ} (d : ¬ n ∣ finrank D.F T)
    (x y : T) (h : atPt ((algebraMap D.F T).comp (algebraMap K D.F)) x y f = 0)
    (p : δ.eval₂ ((algebraMap D.F T).comp (algebraMap K D.F)) x ≠ 0) : HasDegree D A n := by
  haveI := IsAlgClosure.isAlgClosed (R:=D.F) (K:=D.C)
  let j : T →ₐ[D.F] D.C := IsAlgClosed.lift
  let e : T ≃ₐ[D.F] j.fieldRange := AlgEquiv.ofInjectiveField j
  letI := Algebra.compHom T (algebraMap K D.F)
  haveI : IsScalarTower K D.F T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨P⟩ := a T x y h p
  refine ⟨j.fieldRange,e.toLinearEquiv.finiteDimensional,IsGalois.of_algEquiv e,?_,
    ⟨(e.toAlgHom.restrictScalars K).comp P⟩⟩
  rw [← e.toLinearEquiv.finrank_eq]
  exact d

theorem at_dvr (v : Place K) : IsDiscreteValuationRing (integers v) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (FiniteUnits.equiv v)

theorem at_finite (v : Place K) : Finite (ResidueField (integers v)) := by
  haveI := res_finite v
  exact Finite.of_surjective (FiniteUnits.residueMap v) (bijective_residue v).2

theorem at_complete (v : Place K) : IsAdicComplete (maximalIdeal (integers v)) (integers v) := by
  obtain ⟨t,ht⟩ := parameter_at v
  exact LocalIntegers.complete (π:=t) ht

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPGood
section



/-! # Plane models at all good finite places give the required local degrees -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

open IsLocalRing Polynomial Plane
open scoped Polynomial

variable {v : Place K}

theorem at_good (v : Place K) {n : ℕ} (hn : 1 < n)
    {f : (𝓞 K)[X][X]} (hm : f.Monic) {δ : (𝓞 K)[X]}
    (a : Accepts A (change (algebraMap (𝓞 K) K) f) (δ.map (algebraMap (𝓞 K) K)))
    (hg : Irreducible (change
      (algebraMap (ResidueField (integers v)) (AlgebraicClosure (ResidueField (integers v))))
      (change (modPlace v) f)))
    (hd : derivative (change (modPlace v) f) ≠ 0) (hδ : δ.map (modPlace v) ≠ 0) :
    HasDegree (actual v) A n := by
  haveI := at_dvr v
  haveI := at_finite v
  haveI := at_complete v
  obtain ⟨T,m,b,d,g,x,y,t,h,e⟩ :=
    Constants.germ (K:=fieldAt v) (intoRing v) hm δ hg hd hδ hn
  letI : Algebra (actual v).F T := b
  haveI : FiniteDimensional (actual v).F T := d
  haveI : IsGalois (actual v).F T := g
  refine realize (actual v) T a t x y ?_ ?_
  · rw [at_change]
    exact h
  · rw [eval₂_map]
    exact e



end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPIntegral
section




/-! # Sparse degrees for geometric monic integral plane models -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

open IsLocalRing Polynomial Plane
open scoped Polynomial

variable {v : Place K}

theorem sparse_integral {f : (𝓞 K)[X][X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hg : Absolute f) {δ : (𝓞 K)[X]} (hδ : δ ≠ 0)
    (a : Accepts A (change (algebraMap (𝓞 K) K) f) (δ.map (algebraMap (𝓞 K) K))) :
    SparseDegrees K A := by
  obtain ⟨r,hr,u⟩ := opens hm hd hg hδ
  intro n hn
  refine ⟨_,PlaceRing.finite_support hr,fun v hv ↦ ?_⟩
  have h : modPlace v r ≠ 0 := fun e ↦ hv ((vanishes v r).mp e)
  obtain ⟨g,d,t⟩ := u _ (modPlace v) h
  exact at_good v hn hm a (g _ _ (algebraMap (ResidueField (integers v)) (AlgebraicClosure (ResidueField (integers v)))).injective) d t

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPCurve
section



/-! # Sparse degrees from an absolutely irreducible monic plane model over the ground field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

open IsLocalRing Polynomial Plane
open scoped Polynomial

variable {v : Place K}

def Curve (K : Type u) [Field K] [NumberField K] (A : Type u) [CommRing A] [Algebra K A] : Prop :=
  ∃ f : K[X][X], f.Monic ∧ 0 < f.natDegree ∧ Absolute f ∧
    ∃ δ : K[X], δ ≠ 0 ∧ Accepts A f δ

theorem Curve.sparse (h : Curve K A) : SparseDegrees K A := by
  obtain ⟨f,hm,hd,hg,δ,hδ,a⟩ := h
  obtain ⟨g,c,hc,m,hf⟩ := integral_f (R:=𝓞 K) hm
  obtain ⟨e,k,he,ht⟩ := integral_δ (R:=𝓞 K) hδ
  have d : 0 < g.natDegree := by
    rw [← m.natDegree_map (mapRingHom (algebraMap (𝓞 K) K))]
    change 0 < (change (algebraMap (𝓞 K) K) g).natDegree
    rw [hf,natDegree_scaleRoots]
    exact hd
  have h : Absolute g := absolute_of_generic (K:=K) (by rw [hf]; exact scale_absolute hm hg hc)
  apply sparse_integral m d h he
  rw [hf,ht]
  intro D _ _ x y b t
  rw [eval₂_mul,eval₂_C] at t
  exact a D x _ (unscale _ hc b) (mul_ne_zero_iff.mp t).1

def PlaneModels.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) →
    (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
      Curve K A

theorem degrees_of_models (b : PlaneModels.{u}) : LocalDegrees.{u} :=
  fun K _ _ r A _ _ s g p ↦ (b K r A s g p).sparse



end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQDegrees
section




/-! # Unconditional sparse Galois degrees at almost every finite place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open IntermediateField InfiniteGalois

open IsLocalRing Polynomial Plane
open scoped Polynomial

variable {v : Place K}

open Lines

theorem has_curve [Algebra.FiniteType K A] [IsDomain (A ⊗[K] AlgebraicClosure K)] :
    Curve K A := by
  haveI : IsDomain A := Injective.isDomain
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] AlgebraicClosure K)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap K (AlgebraicClosure K)).injective)
  obtain ⟨σ,u,⟨w⟩⟩ := Chart.exists_data K A
  obtain ⟨z,g,hδ⟩ := bertini w.monic w.degree w.regular w.nonzero
  refine ⟨w.f.map (along z),w.monic.map _,?_,g,along z w.δ,hδ,?_⟩
  · rw [w.monic.natDegree_map]
    exact w.degree
  · intro T _ _ x y h d
    obtain ⟨p,hp,_⟩ := w.pull z (algebraMap K T) (t:=x) (y:=y) h d
    exact ⟨⟨p,DFunLike.congr_fun hp⟩⟩

theorem localDegrees : LocalDegrees.{u} := by
  intro K _ _ _ A _ _ s g _
  exact (has_curve (K:=K) (A:=A)).sparse

theorem one_of_weak_split
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (M : SplitWithoutAvoidance.{u}) : OneApproximation.{u} :=
  one_of_degrees_split c localDegrees M




end BUFM.PositiveBG.Specialization.Approx
end

end


-- ExtraArithmetic
section




/-! # Global existence and removal of the avoidance requirement -/

set_option autoImplicit false
set_option Elab.async false
namespace BUFM.PositiveBG.Direct
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Primes Specialization
universe u

theorem artin (d : FiniteReciprocity.{u}) (s : NormClasses.Fundamental.ArithmeticSymbols.{u}) :
    NormClasses.FiniteArtin.{u} :=
  NormClasses.Fundamental.ArithmeticSymbols.full d.every s

theorem points
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (M : Approx.SplitWithoutAvoidance.{u}) : CompletedPoints.FiniteCoordinates.OneApproximation.{u} :=
  Approx.one_of_weak_split c M




end BUFM.PositiveBG.Direct

end


-- RealPlane
section




/-! # Reduction of split approximation to regular arcs of absolutely irreducible monic plane curves -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial TensorProduct
open Plane Lines

variable {I k A σ ι : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Fintype I] [Nonempty I] {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, Algebra k (F i)]

namespace Plane

def AtBase.{a} (k : Type a) [Field k] : Prop :=
  ∀ (I : Type a) [Fintype I] [Nonempty I]
    (F : I → Type a) [∀ i, NontriviallyNormedField (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, LocallyCompactSpace (F i)] [∀ i, Algebra k (F i)],
    Approximation.Independent (fun i ↦ algebraMap k (F i)) →
    (∀ i, DenseRange (algebraMap k (F i))) →
    ∀ f : k[X][X], f.Monic → 0 < f.natDegree → Absolute f →
    ∀ V : ∀ i, Arc f (algebraMap k (F i)), Solution f V

theorem smooth_at_base (M : AtBase k) [∀ i, LocallyCompactSpace (F i)]
    [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i)))
    (x : ι → A) (U : ∀ i, Set (ι → F i)) (ho : ∀ i, IsOpen (U i))
    (p : ∀ i, ∃ P : A →ₐ[k] F i, P ∘ x ∈ U i) :
    ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
      (_ : IsGalois k N) (P : A →ₐ[k] N),
      ∀ i, ∃ j : N →ₐ[k] F i, ∀ τ : N ≃ₐ[k] N, (fun r ↦ j (τ (P (x r)))) ∈ U i := by
  haveI : IsDomain A := Injective.isDomain
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] AlgebraicClosure k)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap k (AlgebraicClosure k)).injective)
  obtain ⟨σ,n,⟨w⟩⟩ := Chart.exists_data k A
  obtain ⟨z,hz,_,v⟩ := w.select h d x U ho p
  choose V hV using v
  have a : 0 < (w.plane z).natDegree := by
    rw [Chart.Data.plane,w.monic.natDegree_map]
    exact w.degree
  exact w.transfer z x U V hV (M I F h d _ (w.monic.map _) a hz V)


end Plane
end BUFM.PositiveBG.Specialization.Approx
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Filter Topology
open scoped TensorProduct
namespace Approximation
variable {k A I J ι : Type u} [Field k] [CommRing A] [Algebra k A]


namespace Target
theorem combineAt [Fintype I] [Fintype J] [Nonempty J] [CharZero k]
    [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (M : Plane.AtBase k) (X : I → Target k) (Y : J → Target k)
    (hX : Pairwise (fun i j ↦ (X i).separates (X j)))
    (hY : Pairwise (fun i j ↦ (Y i).separates (Y j)))
    (h : ∀ i j, (X i).separates (Y j))
    (x : ι → A) (U : ∀ i, (X i).Request x) (V : ∀ j, (Y j).Request x) :
    ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
      (_ : IsGalois k N) (P : A →ₐ[k] N),
      (∀ i, (X i).Met (U i) P) ∧ (∀ j, (Y j).Met (V j) P) := by
  let Z := Sum.elim X Y
  let W : ∀ i, (Z i).Request x := Sum.rec U V
  have a : Independent (fun i ↦ (Z i).into) := by
    rintro (i|i) (j|j) e
    · exact hX (fun f ↦ e (congrArg Sum.inl f))
    · exact h i j
    · exact (h j i).symm
    · exact hY (fun f ↦ e (congrArg Sum.inr f))
  obtain ⟨N,g,r,P,d⟩ := Plane.smooth_at_base (F:=fun i ↦ (Z i).F) M a
    (fun i ↦ (Z i).dense) x (fun i ↦ (W i).U) (fun i ↦ (W i).openSet) (fun i ↦ (W i).point)
  exact ⟨N,g,r,P,fun i ↦ d (.inl i),fun j ↦ d (.inr j)⟩

end Target
end Approximation

end BUFM.PositiveBG.Specialization.Approx
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open Approximation

def RealPlane.{a} : Prop := ∀ (k : Type a) [Field k] [NumberField k], RealBase k → Plane.AtBase k

theorem split_of_real_plane (M : RealPlane.{u}) : SplitWithoutAvoidance.{u} := by
  intro K _ _ rK A _ _ sA gA rA ι _ x S hS U
  letI := hS.fintype
  haveI : Finite (K →+* ℝ) := Finite.of_injective (fun f : K →+* ℝ ↦ f.toRatAlgHom)
    (fun f g e ↦ RingHom.ext fun a ↦ DFunLike.congr_fun e a)
  letI := Fintype.ofFinite (K →+* ℝ)
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  haveI : Nonempty (K →+* ℝ) := ⟨realPoint j (rK j)⟩
  let X (v : S) := finiteTarget v.val
  let D (v : S) : (X v).Request x := ⟨(U v).U,(U v).openSet,(U v).point⟩
  choose g hg using rA
  let R (s : K →+* ℝ) := infinity s x (g s) (hg s)
  have hX : Pairwise (fun i j ↦ (X i).separates (X j)) :=
    fun _ _ h ↦ adic_distinct (fun e ↦ h (Subtype.ext e))
  obtain ⟨N,f,t,P,p,q⟩ := Target.combineAt (M K rK) X arch hX arch_distinct (fun v ↦ across v.val) x D R
  refine ⟨N,f,t,P,totally_real rK ?_,p⟩
  intro s
  obtain ⟨j,_⟩ := q s
  exact descends s j

theorem one_of_real_plane
    (c : ∀ (F : Type u) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F)
    (M : RealPlane.{u}) : OneApproximation.{u} :=
  one_of_weak_split c (split_of_real_plane M)





end BUFM.PositiveBG.Specialization.Approx
end

end
