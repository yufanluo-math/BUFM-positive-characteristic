import CoreBatch00524
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Algebra
import Mathlib.RingTheory.AdjoinRoot


-- Positive.TheAlgebraicallyClosedFieldOfGermsAtAShrinkingParameter
section







/-! # The algebraically closed field of germs on the punctured line -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
/-- The field of germs along the chosen ultrafilter. -/
abbrev Ultra (k : Type u) := Germ (V : Filter ι) k

def term (k : Type u) [Field k] : (ι → k) →+* Ultra V k :=
  Germ.coeRingHom (V : Filter ι)

theorem term_surj (x : Ultra V k) : ∃ t : ι → k, term V k t = x :=
  Germ.inductionOn x fun t ↦ ⟨t,rfl⟩

theorem term_eq {f g : ι → k} : term V k f = term V k g ↔ f =ᶠ[(V : Filter ι)] g :=
  Germ.coe_eq

theorem term_zero {f : ι → k} :
    term V k f = 0 ↔ ∀ᶠ i in (V : Filter ι), f i = 0 :=
  Germ.coe_eq (g:=fun _ ↦ (0 : k))

def sequenceMap (f : ι → R →+* k) : R →+* Ultra V k :=
  (term V k).comp (Pi.ringHom (f:=fun _ ↦ k) f)

theorem ultra_closed [IsAlgClosed k] : IsAlgClosed (Ultra V k) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective (term V k) (term_surj V) p
  let m := (q.map (term V k)).natDegree
  have hm : 0 < m := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  have hc : term V k (q.coeff m) = 1 := by rw [← coeff_map]; exact hp.coeff_natDegree
  have hf : ∀ᶠ i in (V : Filter ι), q.coeff m i = 1 :=
    (term_eq V (g:=fun _ ↦ (1 : k))).mp hc
  let pr := Pi.evalRingHom (fun _ : ι ↦ k)
  have hn (i : ι) : ∃ a : k, q.coeff m i = 1 → (q.map (pr i)).eval a = 0 := by
    by_cases hi : q.coeff m i = 1
    · let r := Pi.evalRingHom (fun _ : ι ↦ k) i
      have hd : (q.map r).degree ≠ 0 := by
        intro he
        have ht := coeff_eq_zero_of_degree_lt (n:=m) (p:=q.map r)
          (by rw [he]; exact_mod_cast hm)
        rw [coeff_map] at ht
        exact one_ne_zero (hi.symm.trans ht)
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hd
      exact ⟨a,fun _ ↦ ha⟩
    · exact ⟨0,fun h ↦ (hi h).elim⟩
  choose t ht using hn
  refine ⟨term V k t,?_⟩
  rw [eval_map,eval₂_at_apply,term_zero]
  refine hf.mono fun i hi ↦ ?_
  have he := ht i hi
  rw [eval_map] at he
  exact (eval₂_at_apply (p:=q) (pr i) t).symm.trans he

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
theorem at_terms (f : ι → R →+* k) (w : ι → k) (P : R[X]) :
    eval₂ (sequenceMap V f) (term V k w) P =
      term V k (fun i ↦ eval₂ (f i) (w i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add,hp,hq]
    exact (map_add (term V k) (fun i ↦ eval₂ (f i) (w i) p)
      (fun i ↦ eval₂ (f i) (w i) q)).symm
  | monomial n x =>
    simp only [eval₂_monomial]
    change term V k (fun i ↦ f i x) * (term V k w)^n = _
    rw [← map_pow,← map_mul]
    rfl

def zValue (z : ι → k) : k[X] →+* Ultra V k :=
  sequenceMap V (fun i ↦ evalRingHom (z i))

theorem zValue_apply (z : ι → k) (p : k[X]) :
    zValue V z p = term V k (fun i ↦ p.eval (z i)) := rfl

theorem equation_at_terms (z w : ι → k) (P : k[X][X]) :
    eval₂ (zValue V z) (term V k w) P = 0 ↔
      ∀ᶠ i in (V : Filter ι), planeValue P (z i) (w i) = 0 := by
  rw [zValue,at_terms,term_zero]
  simp only [planeValue,eval_map]

theorem polynomial_nonzero_near_origin [TopologicalSpace k] [T1Space k]
    {p : k[X]} (h : p ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : k), p.eval z ≠ 0 := by
  let S := (p.roots.toFinset.erase 0 : Finset k)
  have hs : (0 : k) ∈ (S : Set k)ᶜ := by simp [S]
  have hh : (S : Set k)ᶜ ∈ 𝓝 (0 : k) :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds hh,self_mem_nhdsWithin] with z hz hn
  exact fun e ↦ hz (Finset.mem_erase.mpr ⟨hn,Multiset.mem_toFinset.mpr ((mem_roots h).mpr e)⟩)

theorem zValue_injective [TopologicalSpace k] [T1Space k] (z : ι → k)
    (hz : Tendsto z (V : Filter ι) (𝓝[≠] 0)) : Function.Injective (zValue V z) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hn
  rw [zValue_apply,term_zero] at hp
  obtain ⟨i,hi,hj⟩ := (hp.and (hz.eventually (polynomial_nonzero_near_origin hn))).exists
  exact hj hi

end BUFM.PoleInertia

end
end


-- Positive.AReciprocalPolynomialExcludesEscapeToInfinity
section


/-! # A monic relation excludes escape to infinity -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
omit [Field k] in
theorem limit_or_escape [TopologicalSpace k] (w : ι → k) :
    (∃ l, Tendsto w (V : Filter ι) (𝓝 l)) ∨ Tendsto w (V : Filter ι) (cocompact k) := by
  by_cases h : ∃ C : Set k, IsCompact C ∧ ∀ᶠ i in (V : Filter ι), w i ∈ C
  · obtain ⟨C,hC,h⟩ := h
    have hu : (V.map w : Filter k) ≤ principal C := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact h
    obtain ⟨l,_,hl⟩ := hC.ultrafilter_le_nhds (V.map w) hu
    rw [Ultrafilter.coe_map] at hl
    exact Or.inl ⟨l,hl⟩
  · right
    intro S hS
    obtain ⟨C,hC,hCS⟩ := mem_cocompact.mp hS
    exact ((V.em (fun i ↦ w i ∈ C)).resolve_left
      (fun hc ↦ h ⟨C,hC,hc⟩)).mono fun i hi ↦ hCS hi

variable {V}

/-- A root of a monic polynomial with convergent coefficients cannot
escape to infinity. The reciprocal polynomial has value one at zero. -/
theorem limit_of_monic [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    (hi : Tendsto (Inv.inv : k → k) (cocompact k) (𝓝 0))
    (z w : ι → k) (hz : Tendsto z (V : Filter ι) (𝓝 0))
    (P : k[X][X]) (hP : P.Monic) (he : ∀ᶠ i in (V : Filter ι), planeValue P (z i) (w i) = 0) :
    ∃ l, Tendsto w (V : Filter ι) (𝓝 l) := by
  apply (limit_or_escape V w).resolve_right
  intro hw
  have h₀ : ∀ᶠ i in (V : Filter ι), w i ≠ 0 :=
    hw.eventually (show ∀ᶠ x in cocompact k, x ≠ 0 from isCompact_singleton.compl_mem_cocompact)
  have hr : ∀ᶠ i in (V : Filter ι), planeValue P.reverse (z i) (w i)⁻¹ = 0 := by
    filter_upwards [he,h₀] with i hy hn
    letI := invertibleOfNonzero hn
    rw [planeValue,eval_map,← invOf_eq_inv (w i),eval₂_reverse_eq_zero_iff]
    rwa [planeValue,eval_map] at hy
  have hc : Continuous (fun t : k × k ↦ planeValue P.reverse t.1 t.2) :=
    planeValue.cont _ continuous_fst continuous_snd
  have ht : Tendsto (fun i ↦ planeValue P.reverse (z i) (w i)⁻¹) (V : Filter ι)
      (𝓝 (planeValue P.reverse 0 0)) :=
    (hc.tendsto (0,0)).comp (hz.prodMk_nhds (hi.comp hw))
  have hh : planeValue P.reverse 0 0 = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hr.mono fun _ h ↦ h.symm))
  rw [planeValue,eval_map,eval₂_at_zero,coeff_zero_reverse,hP.leadingCoeff,map_one] at hh
  exact one_ne_zero hh

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable {V} [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]

omit [IsTopologicalRing k] in
theorem germ_unique {x : Ultra V k} {a b : k}
    (ha : x.Tendsto (𝓝 a)) (hb : x.Tendsto (𝓝 b)) : a = b := by
  obtain ⟨t,rfl⟩ := term_surj V x
  exact tendsto_nhds_unique (Germ.coe_tendsto.mp ha) (Germ.coe_tendsto.mp hb)

omit [T2Space k] in
theorem germ_add {x y : Ultra V k} {a b : k}
    (ha : x.Tendsto (𝓝 a)) (hb : y.Tendsto (𝓝 b)) :
    (x+y).Tendsto (𝓝 (a+b)) := by
  obtain ⟨t,rfl⟩ := term_surj V x
  obtain ⟨s,rfl⟩ := term_surj V y
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).add (Germ.coe_tendsto.mp hb))

omit [T2Space k] in
theorem germ_mul {x y : Ultra V k} {a b : k}
    (ha : x.Tendsto (𝓝 a)) (hb : y.Tendsto (𝓝 b)) :
    (x*y).Tendsto (𝓝 (a*b)) := by
  obtain ⟨t,rfl⟩ := term_surj V x
  obtain ⟨s,rfl⟩ := term_surj V y
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).mul (Germ.coe_tendsto.mp hb))

theorem residue_of_limits (f : R →+* Ultra V k) (h : ∀ x, ∃ a, (f x).Tendsto (𝓝 a)) :
    ∃ ν : R →+* k, ∀ x, (f x).Tendsto (𝓝 (ν x)) := by
  choose ν hν using h
  refine ⟨{
    toFun := ν
    map_one' := germ_unique (hν 1) ?_
    map_mul' := fun x y ↦ germ_unique (hν (x*y)) ?_
    map_zero' := germ_unique (hν 0) ?_
    map_add' := fun x y ↦ germ_unique (hν (x+y)) ?_
  },hν⟩
  · rw [map_one]
    exact (Germ.coe_tendsto (f:=fun _ : ι ↦ (1 : k))).mpr tendsto_const_nhds
  · rw [map_mul]
    exact germ_mul (hν _) (hν _)
  · rw [map_zero]
    exact (Germ.coe_tendsto (f:=fun _ : ι ↦ (0 : k))).mpr tendsto_const_nhds
  · rw [map_add]
    exact germ_add (hν _) (hν _)

end BUFM.PoleInertia

end
end


-- Positive.TheResidueMapFromAnArbitraryApproachToThePuncture
section


/-! # An embedding of the geometric function field and a residue map by taking limits -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
structure Approach [TopologicalSpace k] (z : ι → k) where
  ψ : ClosedAt k →+* Ultra V k
  extends_z : ∀ p : k[X], ψ (algebraMap k[X] _ p) = zValue V z p
  ν : integralClosure k[X] (ClosedAt k) →+* k
  tends : ∀ x : integralClosure k[X] (ClosedAt k), (ψ x.val).Tendsto (𝓝 (ν x))

variable {V} [TopologicalSpace k] {z : ι → k}

omit [TopologicalSpace k] in
theorem commuted_evaluation (f : E →+* Ultra V k) [Algebra k[X] E]
    (hf : ∀ p : k[X], f (algebraMap k[X] _ p) = zValue V z p)
    (x : E) (P : k[X][X]) : eval₂ (zValue V z) (f x) P = f (aeval x P) := by
  have e : zValue V z = f.comp (algebraMap k[X] E) := RingHom.ext fun p ↦ (hf p).symm
  rw [e,← eval_map,← Polynomial.map_map,eval_map,eval₂_at_apply,eval_map,aeval_def]

theorem Approach.exists_of_tendsto [IsAlgClosed k] [T2Space k] [IsTopologicalRing k]
    (hi : Tendsto (Inv.inv : k → k) (cocompact k) (𝓝 0))
    (h : Tendsto z (V : Filter ι) (𝓝[≠] 0)) : Nonempty (Approach V z) := by
  letI := ultra_closed (k:=k) V
  let a : FunctionFieldAt k →+* Ultra V k :=
    IsFractionRing.lift (zValue_injective V z h)
  letI := a.toAlgebra
  let φ : ClosedAt k →ₐ[FunctionFieldAt k] Ultra V k := IsAlgClosed.lift
  let f := φ.toRingHom
  have hf : ∀ p : k[X], f (algebraMap k[X] _ p) = zValue V z p := by
    intro p
    rw [IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k)]
    exact (φ.commutes _).trans (IsFractionRing.lift_algebraMap (zValue_injective V z h) _)
  let B := integralClosure k[X] (ClosedAt k)
  let r := f.comp B.val.toRingHom
  have hg (x : B) : ∃ c : k, (r x).Tendsto (𝓝 c) := by
    obtain ⟨P,hP,hx⟩ := (show IsIntegral k[X] x.val from x.prop)
    obtain ⟨w,hw⟩ := term_surj V (f x.val)
    have he : ∀ᶠ i in (V : Filter ι), planeValue P (z i) (w i) = 0 := by
      rw [← equation_at_terms,hw,commuted_evaluation f hf,aeval_def,hx,map_zero]
    obtain ⟨c,hc⟩ := limit_of_monic hi z w (tendsto_nhdsWithin_iff.mp h).1 P hP he
    exact ⟨c,show (f x.val).Tendsto (𝓝 c) from hw ▸ hc.germ_tendsto⟩
  obtain ⟨ν,hν⟩ := residue_of_limits r hg
  exact ⟨⟨f,hf,ν,hν⟩⟩

end BUFM.PoleInertia

end
end


-- Positive.TheImageOfTheBaseLineInTheFieldOfGerms
section


/-! # Factoring embeddings through algebraically closed subfields -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
/-- Factor a homomorphism through an embedding that contains its image. -/
theorem factor_map (f : R →+* E) (c : K →+* E) (h : ∀ x, f x ∈ c.range) :
    ∃ r : R →+* K, ∀ x, c (r x) = f x := by
  obtain ⟨d,hd⟩ := c.injective.hasLeftInverse
  let e := RingEquiv.ofLeftInverse hd
  let j := f.codRestrict c.range h
  exact ⟨e.symm.toRingHom.comp j,fun x ↦ congrArg Subtype.val (e.apply_symm_apply (j x))⟩

theorem factor_algebraic [IsAlgClosed K] (F : Type u) [Field F] [Algebra F L]
    [Algebra.IsAlgebraic F L] (f : L →+* E) (c : K →+* E)
    (h : ∀ x : F, f (algebraMap F L x) ∈ c.range) :
    ∃ i : L →+* K, ∀ x, c (i x) = f x := by
  obtain ⟨a,ha⟩ := factor_map (f.comp (algebraMap F L)) c h
  letI := a.toAlgebra
  letI := c.toAlgebra
  letI := (f.comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun t ↦ (ha t).symm
  let j : L →ₐ[F] E := { f with commutes' := fun _ ↦ rfl }
  let B := integralClosure K E
  let e := RingEquiv.ofBijective (algebraMap K B)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K) (K:=B))
  apply factor_map f c
  intro x
  have hx : IsAlgebraic F (f x) :=
    IsAlgebraic.algHom j (Algebra.IsAlgebraic.isAlgebraic (R:=F) x)
  let y : B := ⟨f x,(hx.tower_top K).isIntegral⟩
  exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

theorem factor_from_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (f : S →+* E) (c : K →+* E) (h : ∀ x : R, f (algebraMap R S x) ∈ c.range) :
    ∀ x, f x ∈ c.range := by
  intro x
  obtain ⟨⟨r,t⟩,he⟩ := IsLocalization.surj M x
  obtain ⟨a,ha⟩ := h r
  obtain ⟨b,hb⟩ := h t.val
  refine ⟨a/b,?_⟩
  rw [map_div₀,ha,hb]
  apply (div_eq_iff ((IsLocalization.map_units S t).map f).ne_zero).mpr
  rw [← map_mul]
  exact congrArg f he.symm

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable {V} [TopologicalSpace k] {z : ι → k}

def Approach.onK (a : Approach V z) : FunctionFieldAt k →+* Ultra V k :=
  a.ψ.comp (algebraMap (FunctionFieldAt k) (ClosedAt k))

theorem Approach.on_polynomial (a : Approach V z) (p : k[X]) :
    a.onK (algebraMap k[X] (FunctionFieldAt k) p) = zValue V z p := by
  rw [onK,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,a.extends_z]

theorem Approach.on_constant (a : Approach V z) (x : k) :
    a.onK (algebraMap k[X] (FunctionFieldAt k) (C x)) = term V k (fun _ ↦ x) := by
  simp only [a.on_polynomial,zValue_apply,eval_C]

theorem Approach.on_parameter (a : Approach V z) :
    a.onK (algebraMap k[X] (FunctionFieldAt k) X) = term V k z := by
  simp only [a.on_polynomial,zValue_apply,eval_X]

/-- The map on the original open line has no dependence on the
way the puncture is approached. -/
def lineMap [Algebra L[X] R] (b : L →+* k) (κ : R →+* FunctionFieldAt k) : Prop :=
  (∀ x, κ (algebraMap L[X] R (C x)) = algebraMap k[X] (FunctionFieldAt k) (C (b x))) ∧
    κ (algebraMap L[X] R X) = (algebraMap k[X] (FunctionFieldAt k) X)⁻¹

theorem Approach.base_line [Algebra L[X] R] (s : L[X]) [IsLocalization.Away s R]
    (a : Approach V z) (b : L →+* k) (f : R →+* Ultra V k)
    (hc : ∀ x, f (algebraMap L[X] R (C x)) = term V k (fun _ ↦ b x))
    (ht : term V k z * f (algebraMap L[X] R X) = 1) :
    ∃ κ : R →+* FunctionFieldAt k, lineMap b κ ∧ ∀ x, a.onK (κ x) = f x := by
  letI := a.onK.toAlgebra
  have h : ∀ x, f x ∈ a.onK.range := by
    apply ground_values s (K:=FunctionFieldAt k)
    · intro x
      exact IntermediateField.mem_bot.mpr ⟨_,(a.on_constant (b x)).trans (hc x).symm⟩
    · exact IntermediateField.mem_bot.mpr ⟨(algebraMap k[X] (FunctionFieldAt k) X)⁻¹,
        show a.onK _ = _ by rw [map_inv₀,a.on_parameter,eq_inv_of_mul_eq_one_right ht]⟩
  obtain ⟨κ,hκ⟩ := factor_map f a.onK h
  refine ⟨κ,⟨fun x ↦ a.onK.injective ?_,a.onK.injective ?_⟩,hκ⟩
  · rw [hκ,hc,a.on_constant]
  · rw [hκ,map_inv₀,a.on_parameter,eq_inv_of_mul_eq_one_right ht]

end BUFM.PoleInertia

end
end


-- Positive.RecoveringTheGeometricEmbeddingFromTheOriginalSheetLabels
section


/-! # The geometric generic embedding from the original labels -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable {V} [TopologicalSpace k] {z : ι → k}

theorem lineMap.agree [Algebra L[X] R] (s : L[X]) [IsLocalization.Away s R]
    (a : Approach V z) {b : L →+* k} {κ : R →+* FunctionFieldAt k} (hκ : lineMap b κ)
    (f : R →+* Ultra V k)
    (hc : ∀ x, f (algebraMap L[X] R (C x)) = term V k (fun _ ↦ b x))
    (ht : term V k z * f (algebraMap L[X] R X) = 1) :
    a.onK.comp κ = f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply Polynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply,hκ.1,a.on_constant,hc]
  · simp only [RingHom.comp_apply,hκ.2,map_inv₀,a.on_parameter,eq_inv_of_mul_eq_one_right ht]

theorem Approach.generic [Algebra L[X] R] (s : L[X]) [IsLocalization.Away s R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra R K] [Algebra F K] [IsScalarTower R F K] [Algebra.IsAlgebraic F K]
    (a : Approach V z) (b : L →+* k) (j : K →+* Ultra V k)
    (hc : ∀ x, j (algebraMap R K (algebraMap L[X] R (C x))) = term V k (fun _ ↦ b x))
    (ht : term V k z * j (algebraMap R K (algebraMap L[X] R X)) = 1) :
    ∃ (κ : R →+* FunctionFieldAt k) (i : K →+* ClosedAt k),
      lineMap b κ ∧ (∀ x, a.ψ (i x) = j x) ∧
        algebraMap k[X] (ClosedAt k) X * i (algebraMap R K (algebraMap L[X] R X)) = 1 := by
  obtain ⟨κ,hκ,hf⟩ := a.base_line s b (j.comp (algebraMap R K)) hc ht
  have hr : ∀ x, j (algebraMap F K x) ∈ a.ψ.range := by
    apply factor_from_localization (nonZeroDivisors R) (j.comp (algebraMap F K)) a.ψ
    intro r
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R F K]
    exact ⟨_,hf r⟩
  obtain ⟨i,hi⟩ := factor_algebraic F j a.ψ hr
  refine ⟨κ,i,hκ,hi,a.ψ.injective ?_⟩
  rw [map_mul,a.extends_z,map_one,hi,zValue_apply]
  simp only [eval_X]
  exact ht

end BUFM.PoleInertia

end
end


-- Positive.EvaluationOfARationalExpressionOnVaryingPoints
section


/-! # Evaluating polynomials over the function field on a varying sequence -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable {V} [TopologicalSpace k] {z : ι → k}

theorem Approach.at_sequence (a : Approach V z) (w : ι → k) (Q : k[X][X]) :
    eval₂ a.onK (term V k w) (Q.map (algebraMap k[X] (FunctionFieldAt k))) =
      term V k (fun i ↦ planeValue Q (z i) (w i)) := by
  have h : a.onK.comp (algebraMap k[X] (FunctionFieldAt k)) = zValue V z :=
    RingHom.ext fun p ↦ a.on_polynomial p
  rw [← eval_map,Polynomial.map_map,h,eval_map,zValue,at_terms]
  simp only [planeValue,eval_map]

def rationalValue (Q : k[X][X]) (d : k[X]) (z w : k) : k :=
  planeValue Q z w / d.eval z

theorem Approach.evaluate_quotient (a : Approach V z) (w : ι → k)
    {Q : k[X][X]} {d : k[X]} {p : (FunctionFieldAt k)[X]} (hd : d ≠ 0)
    (he : Q.map (algebraMap k[X] (FunctionFieldAt k)) =
      C (algebraMap k[X] (FunctionFieldAt k) d) * p) :
    term V k (fun i ↦ rationalValue Q d (z i) (w i)) =
      eval₂ a.onK (term V k w) p := by
  have hne : a.onK (algebraMap k[X] (FunctionFieldAt k) d) ≠ 0 :=
    fun e ↦ hd (IsFractionRing.to_map_eq_zero_iff.mp (a.onK.injective (e.trans (map_zero _).symm)))
  have e := a.at_sequence w Q
  rw [he,eval₂_mul,eval₂_C] at e
  change term V k (fun i ↦ planeValue Q (z i) (w i)) / term V k (fun i ↦ d.eval (z i)) = _
  rw [← e,← zValue_apply,← a.on_polynomial,mul_div_cancel_left₀ _ hne]

theorem Approach.read_expression (a : Approach V z) {w : ι → k} {x : ClosedAt k}
    (hx : a.ψ x = term V k w) (p : (FunctionFieldAt k)[X]) :
    eval₂ a.onK (term V k w) p = a.ψ (aeval x p) := by
  rw [← hx,onK,← eval_map,← Polynomial.map_map,eval_map,eval₂_at_apply,eval_map,aeval_def]

end BUFM.PoleInertia

end
end


-- Positive.TheOriginalCoverOverShrinkingPuncturedDiscs
section


/-! # Connected sets of points on the original cover -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K]

/-- Two determinations along connected sets on the original affine
cover. Points are homomorphisms of the original algebra. -/
structure Shrinking [TopologicalSpace k] (l r : S →ₐ[R] K) where
  b : L →+* k
  j : ι → K →+* k
  z : ι → k
  A : ι → Set (k × (S → k))
  left : ∀ i, (z i,fun x ↦ j i (l x)) ∈ A i
  right : ∀ i, (z i,fun x ↦ j i (r x)) ∈ A i
  connected : ∀ i, IsPreconnected (A i)
  point : ∀ i, ∀ w ∈ A i, ∃ f : S →+* k, ⇑f = w.2 ∧
    (∀ x : L, f (algebraMap R S (algebraMap L[X] R (C x))) = b x) ∧
    w.1 * f (algebraMap R S (algebraMap L[X] R X)) = 1
  small : ∀ D ∈ 𝓝[≠] (0 : k), ∀ᶠ i in (V : Filter ι), ∀ w ∈ A i, w.1 ∈ D

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K]
  [TopologicalSpace k] {V} {l r : S →ₐ[R] K} (D : Shrinking (L:=L) (k:=k) V l r)

theorem Shrinking.approach (t : ι → k × (S → k)) (ht : ∀ i, t i ∈ D.A i) :
    Tendsto (fun i ↦ (t i).1) (V : Filter ι) (𝓝[≠] (0 : k)) := by
  exact tendsto_def.mpr fun U hU ↦ (D.small U hU).mono fun i h ↦ h _ (ht i)

theorem Shrinking.basepoint :
    Tendsto D.z (V : Filter ι) (𝓝[≠] (0 : k)) :=
  D.approach (fun i ↦ (D.z i,fun x ↦ D.j i (l x))) D.left

theorem Shrinking.constant (x : L) :
    sequenceMap V D.j (algebraMap R K (algebraMap L[X] R (C x))) =
      term V k (fun _ ↦ D.b x) := by
  apply (term_eq V).mpr
  apply Eventually.of_forall
  intro i
  obtain ⟨f,hf,hc,_⟩ := D.point i _ (D.left i)
  have h := hc x
  rw [hf] at h
  simpa only [AlgHom.commutes] using h

theorem Shrinking.inverse :
    term V k D.z * sequenceMap V D.j (algebraMap R K (algebraMap L[X] R X)) = 1 := by
  refine (term_eq V (f:=fun i ↦ D.z i *
    D.j i (algebraMap R K (algebraMap L[X] R X))) (g:=fun _ ↦ 1)).mpr ?_
  apply Eventually.of_forall
  intro i
  obtain ⟨f,hf,_,hp⟩ := D.point i _ (D.left i)
  rw [hf] at hp
  simpa only [AlgHom.commutes] using hp

end BUFM.PoleInertia

end
end


-- Positive.OneEquationWithNonzeroSpecialFibreForAllDeterminations
section


/-! # A common equation with nonzero special fibre -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
/-- Clear a single denominator for all the coefficients. -/
theorem common_denominator (p : (FunctionFieldAt k)[X]) :
    ∃ (d : k[X]) (P : k[X][X]), d ≠ 0 ∧
      P.map (algebraMap k[X] (FunctionFieldAt k)) =
        C (algebraMap k[X] (FunctionFieldAt k) d) * p := by
  obtain ⟨d,hd⟩ := IsLocalization.integerNormalization_map_to_map
    (nonZeroDivisors k[X]) p
  refine ⟨d.val,_,mem_nonZeroDivisors_iff_ne_zero.mp d.prop,hd.trans ?_⟩
  ext i
  rw [coeff_smul,coeff_C_mul,Algebra.smul_def]

theorem nonvertical (P : k[X][X]) (hp : P.IsPrimitive) :
    P.map (evalRingHom 0) ≠ 0 := by
  intro h
  apply not_isUnit_X (R:=k)
  apply hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  have e := congrArg (fun q : k[X] ↦ q.coeff i) h
  simp only [coeff_map,coeff_zero] at e
  exact e

theorem primitive_equation (p : (FunctionFieldAt k)[X]) (h : p ≠ 0) :
    ∃ (P : k[X][X]) (c : FunctionFieldAt k), P.map (evalRingHom 0) ≠ 0 ∧ c ≠ 0 ∧
      P.map (algebraMap k[X] (FunctionFieldAt k)) = C c * p := by
  obtain ⟨d,Q,hd,hQ⟩ := common_denominator p
  let a := algebraMap k[X] (FunctionFieldAt k)
  have ha : a d ≠ 0 := mt (IsFractionRing.to_map_eq_zero_iff.mp) hd
  have hq : Q ≠ 0 := fun e ↦ mul_ne_zero (C_ne_zero.mpr ha) h
    (hQ.symm.trans (by rw [e,Polynomial.map_zero]))
  have hb : a Q.content ≠ 0 :=
    mt (IsFractionRing.to_map_eq_zero_iff.mp) (mt content_eq_zero_iff.mp hq)
  refine ⟨Q.primPart,(a Q.content)⁻¹ * a d,nonvertical _ (isPrimitive_primPart Q),
    mul_ne_zero (inv_ne_zero hb) ha,?_⟩
  rw [map_mul,mul_assoc,← hQ]
  conv_rhs => arg 2; rw [Q.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C]
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
/-- A single polynomial, with nonzero special fibre, kills the values
of a rational expression on all roots of the same monic polynomial. -/
theorem all_roots_equation (g p : (FunctionFieldAt k)[X]) (hg : g.Monic) :
    ∃ P : k[X][X], P.map (evalRingHom 0) ≠ 0 ∧
      ∀ (F : Type u) [Field F] [Algebra (FunctionFieldAt k) F] (w : F),
        aeval w g = 0 → aeval (aeval w p) (P.map (algebraMap k[X] (FunctionFieldAt k))) = 0 := by
  letI := (AdjoinRoot.powerBasis' hg).finite
  obtain ⟨r,hr,he⟩ := IsIntegral.of_finite (FunctionFieldAt k) (AdjoinRoot.mk g p)
  obtain ⟨P,c,hP,_,hc⟩ := primitive_equation r hr.ne_zero
  refine ⟨P,hP,?_⟩
  intro F _ _ w hw
  let f := AdjoinRoot.liftHom g w hw
  have he' : aeval (AdjoinRoot.mk g p) r = 0 := he
  have hf : f (AdjoinRoot.mk g p) = aeval w p := AdjoinRoot.liftHom_mk _ _
  rw [hc,map_mul,← hf,aeval_algHom_apply _ _ r,he',map_zero,mul_zero]

end BUFM.PoleInertia

end
end


-- Positive.SeparationOfTwoLimitsByChoosingIntermediatePoints
section


/-! # Crossing every intermediate sphere along one ultrafilter -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
/- Crossing between two distinct limits would force a choice of
points on every intervening sphere along the same ultrafilter. -/
omit [Field k] in
theorem choose_crossing [MetricSpace k] {Y : Type*} [TopologicalSpace Y]
    (A : ι → Set Y) (s t : ι → Y) (q : Y → k) (hs : ∀ i, s i ∈ A i)
    (ht : ∀ i, t i ∈ A i) (hp : ∀ i, IsPreconnected (A i))
    (hc : ∀ᶠ i in (V : Filter ι), ContinuousOn q (A i))
    {x y : k} (hx : Tendsto (fun i ↦ q (s i)) (V : Filter ι) (𝓝 x))
    (hy : Tendsto (fun i ↦ q (t i)) (V : Filter ι) (𝓝 y))
    {d : ℝ} (hd : 0 < d) (hd' : d < dist y x) :
    ∃ f : ι → Y, (∀ i, f i ∈ A i) ∧
      ∀ᶠ i in (V : Filter ι), q (f i) ∈ Metric.sphere x d := by
  have ha := (hx.dist (tendsto_const_nhds (x:=x))).eventually_lt_const
    (show dist x x < d by rwa [dist_self])
  have hb := (hy.dist (tendsto_const_nhds (x:=x))).eventually_const_lt hd'
  let P := fun i ↦ ContinuousOn q (A i) ∧ dist (q (s i)) x < d ∧ d < dist (q (t i)) x
  have he (i : ι) : ∃ w ∈ A i, P i → q w ∈ Metric.sphere x d := by
    by_cases h : P i
    · have hg : ContinuousOn (fun w ↦ dist (q w) x) (A i) :=
        (continuous_id.dist (continuous_const (y:=x))).comp_continuousOn h.1
      obtain ⟨w,hw,he⟩ := (hp i).intermediate_value (hs i) (ht i) hg
        (show d ∈ Set.Icc (dist (q (s i)) x) (dist (q (t i)) x) from ⟨h.2.1.le,h.2.2.le⟩)
      exact ⟨w,hw,fun _ ↦ Metric.mem_sphere.mpr he⟩
    · exact ⟨s i,hs i,fun h' ↦ (h h').elim⟩
  choose f hf hh using he
  exact ⟨f,hf,(hc.and (ha.and hb)).mono fun i hi ↦ hh i hi⟩

end BUFM.PoleInertia

end

noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
theorem radius_for_nondegenerate_equation (P : k[X][X]) (hp : P.map (evalRingHom 0) ≠ 0)
    [MetricSpace k] (x y : k) (hne : x ≠ y) :
    ∃ r : ℝ, 0 < r ∧ r < dist y x ∧
      ∀ w ∈ Metric.sphere x r, planeValue P 0 w ≠ 0 := by
  let q := P.map (evalRingHom (0 : k))
  let S := q.roots.toFinset.image (fun w ↦ dist w x)
  have h : ¬ Set.Ioo (0 : ℝ) (dist y x) ⊆ (S : Set ℝ) :=
    fun h ↦ (Set.Ioo_infinite (dist_pos.mpr hne.symm)) (S.finite_toSet.subset h)
  obtain ⟨r,hr,hout⟩ := Set.not_subset.mp h
  refine ⟨r,hr.1,hr.2,fun w hw he ↦ hout ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨w,?_,Metric.mem_sphere.mp hw⟩
  rw [Multiset.mem_toFinset,mem_roots hp]
  exact he

/-- Each selected intermediate point satisfies the same equation in
the germ field. No choice of a common root along an arc is needed. -/
theorem limits_coincide [MetricSpace k] [ProperSpace k] [IsTopologicalRing k]
    {Y : Type*} [TopologicalSpace Y]
    (A : ι → Set Y) (s t : ι → Y) (z q : Y → k) (hs : ∀ i, s i ∈ A i)
    (ht : ∀ i, t i ∈ A i) (hp : ∀ i, IsPreconnected (A i))
    (hc : ∀ᶠ i in (V : Filter ι), ContinuousOn q (A i))
    (P : k[X][X]) (hP : P.map (evalRingHom 0) ≠ 0)
    (he : ∀ f : ι → Y, (∀ i, f i ∈ A i) →
      Tendsto (fun i ↦ z (f i)) (V : Filter ι) (𝓝 0) ∧
        ∀ᶠ i in (V : Filter ι), planeValue P (z (f i)) (q (f i)) = 0)
    {x y : k} (hx : Tendsto (fun i ↦ q (s i)) (V : Filter ι) (𝓝 x))
    (hy : Tendsto (fun i ↦ q (t i)) (V : Filter ι) (𝓝 y)) : x = y := by
  by_contra hne
  obtain ⟨d,hd,hd',hr⟩ := radius_for_nondegenerate_equation P hP _ _ hne
  obtain ⟨U,hU,hu⟩ := no_roots_near_the_sphere P _ _ hr
  obtain ⟨f,hf,hsph⟩ := choose_crossing V A s t q hs ht hp hc hx hy hd hd'
  obtain ⟨hz,hq⟩ := he f hf
  obtain ⟨i,hi,hj,hk⟩ := ((hz.eventually_mem hU).and (hsph.and hq)).exists
  exact hu _ hi _ hj hk

end BUFM.PoleInertia

end
end


-- Positive.TheSameEquationOnEverySelectionOfIntermediatePoints
section



/-! # One monic equation on all choices of intermediate points -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K]
  [TopologicalSpace k] {V} {l r : S →ₐ[R] K} (D : Shrinking (L:=L) (k:=k) V l r)

theorem Shrinking.fixed_equation [Module.Finite R S] (s : L[X]) [IsLocalization.Away s R]
    {κ : R →+* FunctionFieldAt k} (hκ : lineMap D.b κ) (y : S) :
    ∃ g : (FunctionFieldAt k)[X], g.Monic ∧
      ∀ t : ι → k × (S → k), (∀ i, t i ∈ D.A i) →
        ∀ a : Approach V (fun i ↦ (t i).1),
        eval₂ a.onK (term V k (fun i ↦ (t i).2 y)) g = 0 := by
  obtain ⟨P,hP,h⟩ := IsIntegral.of_finite R y
  refine ⟨P.map κ,hP.map _,?_⟩
  intro t ht a
  choose f hf hc hp using (fun i ↦ D.point i (t i) (ht i))
  let F := sequenceMap V f
  have he : a.onK.comp κ = F.comp (algebraMap R S) := by
    apply lineMap.agree s a hκ
    · intro x
      exact (term_eq V).mpr (Eventually.of_forall fun i ↦ hc i x)
    · exact (term_eq V (f:=fun i ↦ (t i).1 *
        f i (algebraMap R S (algebraMap L[X] R X))) (g:=fun _ ↦ 1)).mpr
        (Eventually.of_forall hp)
  have hw : term V k (fun i ↦ (t i).2 y) = F y :=
    (term_eq V).mpr (Eventually.of_forall fun i ↦ congrFun (hf i).symm y)
  rw [eval₂_map,he,hw,← eval_map,← Polynomial.map_map,eval_map,eval₂_at_apply,
    eval_map,h,map_zero]

theorem Shrinking.continuous_expression [T1Space k] [IsTopologicalRing k] [HasContinuousInv₀ k]
    (y : S) {d : k[X]} (hd : d ≠ 0) (Q : k[X][X]) :
    ∀ᶠ i in (V : Filter ι), ContinuousOn
      (fun t : k × (S → k) ↦ rationalValue Q d t.1 (t.2 y)) (D.A i) := by
  have he : ∀ᶠ i in (V : Filter ι), ∀ t ∈ D.A i, d.eval t.1 ≠ 0 :=
    D.small _ (polynomial_nonzero_near_origin hd)
  have hc : Continuous (fun z : k ↦ d.eval z) := d.continuous_eval₂ (RingHom.id k)
  refine he.mono fun i hi ↦ ?_
  exact (planeValue.cont Q continuous_fst ((continuous_apply y).comp continuous_snd)).continuousOn.div
    (hc.comp continuous_fst).continuousOn hi

end BUFM.PoleInertia

end
end


-- Positive.TheTwoLimitsOfEachExpressionOnTheOriginalCoverCoincide
section




/-! # Coincidence of the two limits on the original affine cover -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology

variable {ι : Type} (V : Ultrafilter ι)
variable [Algebra L[X] R] [Algebra R S] [Algebra R K]
  [MetricSpace k] [ProperSpace k] [IsTopologicalRing k] [HasContinuousInv₀ k]
  {V} {l r : S →ₐ[R] K} (D : Shrinking (L:=L) (k:=k) V l r)

theorem Shrinking.same_limit [Module.Finite R S] [IsAlgClosed k]
    (hi : Tendsto (Inv.inv : k → k) (cocompact k) (𝓝 0))
    (s : L[X]) [IsLocalization.Away s R]
    {κ : R →+* FunctionFieldAt k} (hκ : lineMap D.b κ) (y : S)
    {p : (FunctionFieldAt k)[X]} {d : k[X]} {Q : k[X][X]} (hd : d ≠ 0)
    (hq : Q.map (algebraMap k[X] (FunctionFieldAt k)) =
      C (algebraMap k[X] (FunctionFieldAt k) d) * p) {u v : k}
    (hu : Tendsto (fun i ↦ rationalValue Q d (D.z i) (D.j i (l y))) (V : Filter ι) (𝓝 u))
    (hv : Tendsto (fun i ↦ rationalValue Q d (D.z i) (D.j i (r y))) (V : Filter ι) (𝓝 v)) :
    u = v := by
  obtain ⟨g,hg,hroot⟩ := D.fixed_equation s hκ y
  obtain ⟨P,hP,he⟩ := all_roots_equation g p hg
  refine limits_coincide V D.A (fun i ↦ (D.z i,fun x ↦ D.j i (l x)))
    (fun i ↦ (D.z i,fun x ↦ D.j i (r x))) Prod.fst
    (fun t ↦ rationalValue Q d t.1 (t.2 y)) D.left D.right D.connected
    (D.continuous_expression y hd Q) P hP ?_ hu hv
  intro t ht
  have hz := D.approach t ht
  obtain ⟨a⟩ := Approach.exists_of_tendsto hi hz
  letI := a.onK.toAlgebra
  let w := fun i ↦ (t i).2 y
  have hm := he (Ultra V k) (term V k w) (hroot t ht a)
  refine ⟨(tendsto_nhdsWithin_iff.mp hz).1,?_⟩
  rw [← equation_at_terms]
  have hf : a.onK.comp (algebraMap k[X] (FunctionFieldAt k)) =
      zValue V (fun i ↦ (t i).1) := RingHom.ext fun x ↦ a.on_polynomial x
  rw [a.evaluate_quotient w hd hq,← hf,← eval₂_map]
  exact hm

end BUFM.PoleInertia

end
end
