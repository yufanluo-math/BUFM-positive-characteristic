import CoreBatch10156
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.IntegralClosure


-- Positive.IntegralLocalization
section




/-! # Enlarging a local coefficient ring inside a field -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {D R E : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing R] [Field E]

theorem extend_by_integral (D : Type u) [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [Algebra D R] [Module.Finite D R] [Nontrivial R]
    (i : R →+* E) (hi : Function.Injective i) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B)
      (j : R →+* B) (k : B →+* E), Function.Injective k ∧
      IsLocalHom (j.comp (algebraMap D R)) ∧ ∀ x, k (j x) = i x := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let B := Localization.AtPrime m
  let j := algebraMap R B
  have hn : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B
    (IsNoetherianRing.of_finite D R)
  have hu : ∀ x : m.primeCompl, IsUnit (i x.val) := by
    intro x
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact x.property ((hi (h.trans (map_zero i).symm)).symm ▸ m.zero_mem)
  let k : B →+* E := IsLocalization.lift hu
  have h : ∀ x, k (j x) = i x := IsLocalization.lift_eq hu
  refine ⟨B,inferInstance,inferInstance,hn,j,k,?_,?_,h⟩
  · apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun x y ↦ ⟨fun e ↦ (h x).symm.trans ((congrArg k e).trans (h y)),
      fun e ↦ congrArg j (hi e)⟩
  apply ((local_hom_TFAE _).out 0 4).mpr
  have he : Ideal.comap (algebraMap D R) m = maximalIdeal D :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m)
  rw [← he]
  ext x
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff B m (algebraMap D R x)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OneDenominator
section


/-! # One denominator for finitely many algebraic scalars -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {D R E : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing R] [Field E]

theorem enlarge_coefficients {O : Type u} [CommRing O] [IsDomain O]
    [Algebra O D] [Algebra O E] [Algebra.IsAlgebraic O E] (hf : Function.Injective (algebraMap O E))
    (i : D →+* E) (hi : ∀ x, i (algebraMap O D x) = algebraMap O E x)
    (W : Set E) (hw : W.Finite) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B)
      (j : D →+* B) (k : B →+* E), Function.Injective k ∧
      IsLocalHom j ∧ (∀ x, k (j x) = i x) ∧
      ∀ z ∈ W, ∃ x y, k y ≠ 0 ∧ z * k y = k x := by
  classical
  letI := i.toAlgebra
  letI : IsScalarTower O D E := IsScalarTower.of_algebraMap_eq (fun x ↦ (hi x).symm)
  obtain ⟨a,ha,hm⟩ := Algebra.IsAlgebraic.exists_integral_multiples O hw.toFinset
  let T := (a • ·) '' W
  have ht : ∀ x ∈ T, IsIntegral D x := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hm _ (hw.mem_toFinset.mpr hx)).tower_top
  let R₁ := Algebra.adjoin D T
  haveI : Module.Finite D R₁ :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (hw.image _) ht
  obtain ⟨B,_,_,_,j,k,hk,hj,he⟩ := extend_by_integral D R₁.val.toRingHom
    (show Function.Injective (fun x : R₁ ↦ (x : E)) from Subtype.val_injective)
  refine ⟨B,inferInstance,inferInstance,inferInstance,_,k,hk,hj,?_,?_⟩
  · intro x
    exact he (algebraMap D R₁ x)
  intro z hz
  let t : R₁ := ⟨a • z,Algebra.subset_adjoin (Set.mem_image_of_mem _ hz)⟩
  let u := algebraMap D R₁ (algebraMap O D a)
  have hu : k (j u) = algebraMap O E a := (he u).trans (hi a)
  refine ⟨j t,j u,?_,?_⟩
  · rw [hu]
    exact (map_ne_zero_iff _ hf).mpr ha
  rw [hu,he,mul_comm]
  exact (Algebra.smul_def a z).symm

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ExtendIntegralForms
section


/-! # Integral models after a local coefficient extension -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {D : Type u} [CommRing D] [IsLocalRing D]

theorem extend_forms {B : Type u} [CommRing B] [IsLocalRing B]
    (j : D →+* B) [IsLocalHom j] {t : cmGroup ρ →* Matrix ι ι D} (ht : IntegralForms t) :
    IntegralForms (j.mapMatrix.toMonoidHom.comp t) := by
  intro n
  have h : Ideal.map j (maximalIdeal D) ≤ maximalIdeal B :=
    ((local_hom_TFAE _).out 0 2).mp (inferInstance : IsLocalHom j)
  have he : maximalIdeal D ^ n ≤ Ideal.comap j (maximalIdeal B ^ n) :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono h n)
  let q := Ideal.quotientMap _ j he
  exact (ht n).comp q.mapMatrix

structure SingleModel (O : Type u) [CommRing O] [IsLocalRing O] [Algebra O F]
    (r : cmGroup ρ →* Matrix ι ι F) where
  ring : Type u
  [comm : CommRing ring]
  [loc : IsLocalRing ring]
  [nt : IsNoetherianRing ring]
  [alg : Algebra O ring]
  [localMap : IsLocalHom (algebraMap O ring)]
  i : ring →+* F
  compatible : ∀ x, i (algebraMap O ring x) = algebraMap O F x
  t : cmGroup ρ →* Matrix ι ι ring
  adic : IntegralForms t
  U : GL ι F
  conjugate : ∀ g, r g = U.val * i.mapMatrix (t g) * U.inv

attribute [instance] SingleModel.comm SingleModel.loc SingleModel.nt
  SingleModel.alg SingleModel.localMap

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.IntegralVariants
section


/-! # From one Galois lattice to integral coordinates for all finite families of scalars -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {D : Type u} [CommRing D] [IsLocalRing D]

omit [IsDiscreteValuationRing O] in
theorem SingleModel.models [Algebra.IsAlgebraic O F] [CharP (ResidueField O) p]
    (U : SingleModel O r) (hf : Function.Injective (algebraMap O F)) :
    CoefficientModels p O r := by
  intro W hw
  obtain ⟨B,_,_,_,j,k,hk,hj,he,ha⟩ := enlarge_coefficients hf U.i U.compatible W hw
  letI : Algebra O B := (j.comp (algebraMap O U.ring)).toAlgebra
  haveI : IsLocalHom (algebraMap O B) := RingHom.isLocalHom_comp j (algebraMap O U.ring)
  haveI : CharP (ResidueField B) p :=
    charP_of_injective_ringHom (ResidueField.map (algebraMap O B)).injective p
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    k,_,U.U,hk,fun x ↦ (he _).trans (U.compatible x),extend_forms j U.adic,?_,ha⟩
  intro g
  rw [U.conjugate g]
  have ee : k.comp j = U.i := RingHom.ext he
  change _ = U.U.val * k.mapMatrix (j.mapMatrix (U.t g)) * U.U.inv
  rw [← RingHom.comp_apply,RingHom.mapMatrix_comp,ee]

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CompactCommonScale
section


/-! # Uniform clearing of denominators without a norm on the algebraic closure -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [TopologicalSpace D] [CompactSpace D] [T2Space D] [IsTopologicalRing D]
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E]
    [TopologicalSpace G] [CompactSpace G] {i : D →+* E}

omit [T2Space D] in
theorem punctured_compact [Infinite D] {U : Set D} (hu : IsOpen U) (hz : 0 ∈ U) :
    ∃ d ∈ U, d ≠ 0 := by
  by_contra! h
  have he : U = {0} := Set.Subset.antisymm (fun _ hx ↦ h _ hx) (singleton_subset_iff.mpr hz)
  rw [he] at hu
  haveI : DiscreteTopology D := discreteTopology_iff_isOpen_singleton_zero.mpr hu
  exact (Set.infinite_univ (α := D)) (isCompact_univ.finite inferInstance)

theorem scale [Infinite D] [PreValuationRing D] [Finite ι]
    (hi : Continuous i) (r : G → Matrix ι ι E) (hr : ∀ a b, Continuous fun g ↦ r g a b)
    (h : ∀ g a b, ∃ x y, i y ≠ 0 ∧ r g a b * i y = i x) :
    ∃ d : D, d ≠ 0 ∧ ∀ g a b, ∃ x, i x = i d * r g a b := by
  let S : ι → ι → Set (D × D × G) :=
    fun a b ↦ {t | i t.1 * r t.2.2 a b * i t.2.1 = 1}
  have hs (a b) : IsClosed (S a b) := isClosed_eq
    (((hi.comp continuous_fst).mul ((hr a b).comp continuous_snd.snd)).mul
      (hi.comp continuous_snd.fst)) continuous_const
  let B := ⋃ a, ⋃ b, Prod.fst '' S a b
  have hb : IsClosed B := isClosed_iUnion_of_finite fun a ↦
    isClosed_iUnion_of_finite fun b ↦ ((hs a b).isCompact.image continuous_fst).isClosed
  have hz : (0 : D) ∈ Bᶜ := by
    simp only [B,mem_compl_iff,mem_iUnion]
    rintro ⟨a,b,⟨d,x,g⟩,he,rfl⟩
    change i 0 * r g a b * i x = 1 at he
    simp at he
  obtain ⟨d,hd,hn⟩ := punctured_compact hb.isOpen_compl hz
  refine ⟨d,hn,?_⟩
  intro g a b
  obtain ⟨x,y,hy,hx⟩ := h g a b
  have he : i d * r g a b * i y = i (d*x) := by rw [mul_assoc,hx,map_mul]
  obtain ⟨c,hc|hc⟩ := ValuationRing.cond y (d*x)
  · refine ⟨c,mul_right_cancel₀ hy ?_⟩
    rw [he,← hc,map_mul,mul_comm]
  exfalso
  apply hd
  apply mem_iUnion.mpr
  refine ⟨a,mem_iUnion.mpr ⟨b,(d,c,g),?_,rfl⟩⟩
  change i d * r g a b * i c = 1
  apply mul_right_cancel₀ hy
  rw [mul_right_comm,he,← map_mul,hc,one_mul]

end BUFM.Primes.Scaling

end
end


-- Positive.BoundedOrbitModule
section


/-! # Integral vectors with integral orbit -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [Fintype ι] [DecidableEq ι] [Group G] (i : D →+* E)
    (r : G →* Matrix ι ι E) {d : D}

def orbitModule : Submodule D (ι → D) where
  carrier := {v | ∀ g, ∃ w : ι → D, i ∘ w = r g *ᵥ (i ∘ v)}
  zero_mem' := by
    intro g
    exact ⟨0,by rw [show i ∘ (0 : ι → D) = 0 by ext; simp,mulVec_zero]⟩
  add_mem' := by
    intro x y hx hy g
    obtain ⟨v,hv⟩ := hx g
    obtain ⟨w,hw⟩ := hy g
    have ha (a b : ι → D) : i ∘ (a+b) = (i ∘ a) + (i ∘ b) := by ext; simp
    exact ⟨v+w,by rw [ha,hv,hw,ha,mulVec_add]⟩
  smul_mem' := by
    intro a x hx g
    obtain ⟨v,hv⟩ := hx g
    have hm (y : ι → D) : i ∘ (a • y) = i a • (i ∘ y) := by ext; simp
    exact ⟨a • v,by rw [hm,hv,hm,mulVec_smul]⟩

theorem orbit_stable (v : orbitModule i r) (g : G) :
    ∃ w : orbitModule i r, i ∘ w.val = r g *ᵥ (i ∘ v.val) := by
  obtain ⟨z,hz⟩ := v.property g
  refine ⟨⟨z,?_⟩,hz⟩
  intro h
  obtain ⟨t,ht⟩ := v.property (h*g)
  exact ⟨t,by rw [hz,mulVec_mulVec,← map_mul,ht]⟩

theorem full_orbit (hd : ∀ g a b, ∃ x, i x = i d * r g a b) (v : ι → D) :
    d • v ∈ orbitModule i r := by
  intro g
  choose z hz using hd g
  refine ⟨fun a ↦ ∑ b, z a b * v b,?_⟩
  ext a
  simp only [Function.comp_apply,map_sum,map_mul,hz,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc,mul_left_comm]

end BUFM.Primes.Scaling

end
end


-- Positive.FullOrbitBasis
section


/-! # A full basis over the coefficient DVR -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [Fintype ι] [DecidableEq ι] [Group G] (i : D →+* E)
    (r : G →* Matrix ι ι E) {d : D}

omit [DecidableEq ι]
variable {S : Submodule D (ι → D)} {i}

theorem full_basis [IsDomain D] [IsPrincipalIdealRing D] (hd : d ≠ 0)
    (h : ∀ x, d • x ∈ S) : Nonempty (Basis ι D S) := by
  let f := (d • (LinearMap.id : (ι → D) →ₗ[D] (ι → D))).codRestrict S h
  have hf : Function.Injective f := by
    intro x y he
    ext a
    have hxy : d * x a = d * y a := congrFun (congrArg Subtype.val he) a
    exact mul_left_cancel₀ hd hxy
  have he := le_antisymm S.finrank_le (LinearMap.finrank_le_finrank_of_injective hf)
  obtain ⟨n,b⟩ := Submodule.basisOfPid (Pi.basisFun D ι) S
  rw [finrank_eq_card_basis b,finrank_pi] at he
  exact ⟨b.reindex (Fintype.equivOfCardEq he)⟩

def basisMatrix (i : D →+* E) (b : Basis ι D S) : Matrix ι ι E :=
  Matrix.of fun a c ↦ i ((b c).val a)

theorem coordinates (i : D →+* E) (b : Basis ι D S) (v : S) :
    basisMatrix i b *ᵥ (i ∘ b.equivFun v) = i ∘ v.val := by
  ext a
  have h := congrArg (fun x : S ↦ i (x.val a)) (b.sum_equivFun v)
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul] at h
  simp only [mulVec,dotProduct,basisMatrix,of_apply,Function.comp_apply]
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end BUFM.Primes.Scaling

end
end


-- Positive.FullOrbitMatrix
section


/-! # Invertibility of the basis matrix after extending coefficients -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [Fintype ι] [DecidableEq ι] [Group G] (i : D →+* E)
    (r : G →* Matrix ι ι E) {d : D}

theorem basis_unit {S : Submodule D (ι → D)} (b : Basis ι D S) (hd : i d ≠ 0)
    (h : ∀ x, d • x ∈ S) :
    ∃ U : GL ι E, U.val = basisMatrix i b := by
  let v : ι → S := fun a ↦ ⟨d • (1 : Matrix ι ι D)ᵀ a,h _⟩
  let M : Matrix ι ι E := Matrix.of fun a c ↦ i (b.equivFun (v c) a)
  have he : basisMatrix i b * M = i d • (1 : Matrix ι ι E) := by
    ext a c
    have hx := congrFun (coordinates i b (v c)) a
    change (basisMatrix i b *ᵥ (i ∘ b.equivFun (v c))) a = _
    rw [hx]
    simp only [Function.comp_apply,v,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
      map_mul,transpose_apply,Matrix.one_apply]
    split <;> simp
  have hinv : basisMatrix i b * ((i d)⁻¹ • M) = 1 := by
    rw [Matrix.mul_smul,he,smul_smul,inv_mul_cancel₀ hd,one_smul]
  exact ⟨⟨_,_,hinv,Matrix.mul_eq_one_comm.mp hinv⟩,rfl⟩

theorem intertwine (b : Basis ι D (orbitModule i r)) (g : G) :
    ∃ A : Matrix ι ι D, basisMatrix i b * i.mapMatrix A = r g * basisMatrix i b := by
  choose w hw using fun c ↦ orbit_stable i r (b c) g
  refine ⟨Matrix.of fun a c ↦ b.equivFun (w c) a,?_⟩
  ext a c
  change (basisMatrix i b *ᵥ (i ∘ b.equivFun (w c))) a =
    (r g *ᵥ (i ∘ (b c).val)) a
  rw [coordinates,hw]

end BUFM.Primes.Scaling

end
end


-- Positive.FullOrbitRepresentation
section


/-! # Conjugating the representation into the valuation ring -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [Fintype ι] [DecidableEq ι] [Group G] (i : D →+* E)
    (r : G →* Matrix ι ι E) {d : D}

theorem integral [IsDomain D] [IsPrincipalIdealRing D]
    (hi : Function.Injective i) (h : d ≠ 0) (hd : ∀ g a b, ∃ x, i x = i d * r g a b) :
    ∃ (t : G →* Matrix ι ι D) (U : GL ι E),
      ∀ g, r g = U.val * i.mapMatrix (t g) * U.inv := by
  obtain ⟨b⟩ := full_basis h (full_orbit i r hd)
  obtain ⟨U,hu⟩ := basis_unit i b ((map_ne_zero_iff i hi).mpr h) (full_orbit i r hd)
  choose a ha using intertwine i r b
  rw [← hu] at ha
  have he (g : G) : i.mapMatrix (a g) = U.inv * r g * U.val := by
    rw [Matrix.mul_assoc,← ha,← Matrix.mul_assoc,U.inv_val,one_mul]
  have hm : Function.Injective (i.mapMatrix (m := ι)) := Matrix.map_injective hi
  let t : G →* Matrix ι ι D := {
    toFun := a
    map_one' := hm (by rw [he,map_one,map_one,mul_one,U.inv_val])
    map_mul' := fun g h ↦ hm (by
      rw [he,map_mul,map_mul,he,he]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ U.val U.inv,U.val_inv,mul_one]) }
  refine ⟨t,U,?_⟩
  intro g
  change r g = U.val * i.mapMatrix (a g) * U.inv
  rw [ha,Matrix.mul_assoc,U.val_inv,mul_one]

end BUFM.Primes.Scaling

end
end


-- Positive.CompactCoordinateChange
section


/-! # Continuity of the integral conjugate -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [TopologicalSpace D] [CompactSpace D] [T2Space D] [IsTopologicalRing D]
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E]
    [TopologicalSpace G] [CompactSpace G] {i : D →+* E}

open Filter Topology
variable [Fintype ι] [DecidableEq ι] [Group G] {r : G →* Matrix ι ι E}

omit [CompactSpace G] [IsTopologicalRing D] [T2Space D] in
theorem integral_continuous (hi : Function.Injective i) (hc : Continuous i)
    (hr : ∀ a b, Continuous fun g ↦ r g a b) {t : G →* Matrix ι ι D} {U : GL ι E}
    (he : ∀ g, r g = U.val * i.mapMatrix (t g) * U.inv) :
    ∀ a b, Continuous fun g ↦ t g a b := by
  have hh (g : G) : U.inv * r g * U.val = i.mapMatrix (t g) := by
    rw [he g,← Matrix.mul_assoc,← Matrix.mul_assoc,U.inv_val,one_mul,
      Matrix.mul_assoc,U.inv_val,mul_one]
  have hx : Continuous fun g ↦ U.inv * r g * U.val :=
    (continuous_const.matrix_mul (continuous_matrix hr)).matrix_mul continuous_const
  simp_rw [hh] at hx
  intro a b
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr (hx.matrix_elem a b)

end BUFM.Primes.Scaling

end
end


-- Positive.CompactPrecision
section




/-! # Open powers and cofinality for compact Noetherian coefficient rings -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [TopologicalSpace D] [CompactSpace D] [T2Space D] [IsTopologicalRing D]
    [TopologicalSpace E] [T2Space E] [IsTopologicalRing E]
    [TopologicalSpace G] [CompactSpace G] {i : D →+* E}

open Filter Topology
variable [Fintype ι] [DecidableEq ι] [Group G] {r : G →* Matrix ι ι E}

variable [IsLocalRing D] [IsNoetherianRing D]

theorem cofinal (D : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [TopologicalSpace D] [CompactSpace D] [T2Space D] [IsTopologicalRing D] :
    Polar.CofinalPowers D := by
  intro U hu
  obtain ⟨V,hv,ho,hz⟩ := mem_nhds_iff.mp hu
  let S := fun n : ℕ ↦ (↑(maximalIdeal D ^ n) : Set D)ᶜ
  have hc : Vᶜ ⊆ ⋃ n, S n := by
    intro x hx
    by_contra hn
    have hm (n) : x ∈ maximalIdeal D ^ n := by
      by_contra he
      exact hn (mem_iUnion.mpr ⟨n,he⟩)
    have he : x = 0 := by
      apply (inferInstance : IsHausdorff (maximalIdeal D) D).haus
      intro n
      apply SModEq.zero.mpr
      simpa using Submodule.smul_mem_smul (hm n) (show (1 : D) ∈ (⊤ : Submodule D D) from trivial)
    exact hx (he ▸ hz)
  have hs : Monotone S := fun _ _ h ↦ compl_subset_compl.mpr (Ideal.pow_le_pow_right h)
  obtain ⟨n,hn⟩ := ho.isClosed_compl.isCompact.elim_directed_cover S
    (fun _ ↦ (IsNoetherianRing.isClosed_ideal _).isOpen_compl) hc hs.directed_le
  exact ⟨n,fun x hx ↦ hv (by by_contra h; exact hn h hx)⟩

omit [CompactSpace G] in
theorem precision {t : G →* Matrix ι ι D} (hc : ∀ a b, Continuous fun g ↦ t g a b)
    (n : ℕ) : IsLocallyConstant (fun g ↦ (Ideal.Quotient.mk (maximalIdeal D ^ n)).mapMatrix (t g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have he : ∀ᶠ y in 𝓝 g, ∀ a b, t y a b - t g a b ∈ maximalIdeal D ^ n := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    exact ((isOpen_maximalIdeal_pow D n).preimage
      ((hc a b).sub continuous_const)).mem_nhds (by simp)
  filter_upwards [he] with y hy
  ext a b
  exact Ideal.Quotient.eq.mpr (hy a b)

end BUFM.Primes.Scaling

end
end


-- Positive.CompactLocalDomain
section



/-! # Locality of compact Hausdorff Noetherian domains -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

theorem compact_local (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] :
    IsLocalRing R := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨m,hm,?_⟩
  intro q hq
  let S := fun n : ℕ ↦ (↑(q ^ n) : Set R)ᶜ
  have hc : (↑m : Set R)ᶜ ⊆ ⋃ n, S n := by
    intro x hx
    by_contra hn
    have he : x ∈ ⨅ n : ℕ, q^n := Ideal.mem_iInf.mpr (by
      intro n
      by_contra h
      exact hn (mem_iUnion.mpr ⟨n,h⟩))
    rw [Ideal.iInf_pow_eq_bot_of_isDomain q hq.ne_top,Ideal.mem_bot] at he
    exact hx (he ▸ m.zero_mem)
  have hs : Monotone S := fun _ _ h ↦ compl_subset_compl.mpr (Ideal.pow_le_pow_right h)
  obtain ⟨n,hn⟩ := (Ideal.isOpen_of_isMaximal m).isClosed_compl.isCompact.elim_directed_cover S
    (fun _ ↦ (IsNoetherianRing.isClosed_ideal _).isOpen_compl) hc hs.directed_le
  apply hq.eq_of_le hm.ne_top
  intro x hx
  apply hm.isPrime.mem_of_pow_mem n
  by_contra h
  exact hn h (Ideal.pow_mem_pow hx n)

theorem valuation_of_finite [IsDiscreteValuationRing O] (R : Type u) [CommRing R]
    [IsDomain R] [IsDedekindDomain R] [IsLocalRing R] [Algebra O R] [Module.Finite O R]
    (hi : Function.Injective (algebraMap O R)) : IsDiscreteValuationRing R := by
  have hn : ¬IsField R := fun h ↦ IsDiscreteValuationRing.not_isField O
    (isField_of_isIntegral_of_isField hi h)
  exact ((IsDiscreteValuationRing.TFAE R hn).out 0 2).mpr (inferInstance : IsDedekindDomain R)

end BUFM.Primes.Scaling

end
end


-- Positive.CompactOverring
section


/-! # The topology and the local structure of a finite coefficient extension -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

omit [IsDiscreteValuationRing O] [IsDomain O] in
theorem finite_topology (j : R →+* E) (hj : Function.Injective j)
    (he : ∀ a, j (algebraMap O R a) = algebraMap O E a)
    (hc : Continuous (algebraMap O E)) :
    ∃ (_ : TopologicalSpace R) (_ : IsTopologicalRing R) (_ : T2Space R) (_ : CompactSpace R),
      Continuous j := by
  letI := TopologicalSpace.induced j inferInstance
  have ht := Topology.IsEmbedding.induced hj
  haveI : IsTopologicalRing R := {
    continuous_add := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_add]
      exact (ht.continuous.comp continuous_fst).add (ht.continuous.comp continuous_snd))
    continuous_mul := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_mul]
      exact (ht.continuous.comp continuous_fst).mul (ht.continuous.comp continuous_snd))
    continuous_neg := ht.continuous_iff.mpr (by
      simp only [Function.comp_def,map_neg]
      exact ht.continuous.neg) }
  have hm : Continuous (algebraMap O R) :=
    ht.continuous_iff.mpr (by simpa only [Function.comp_def,he] using hc)
  haveI : ContinuousSMul O R := continuousSMul_of_algebraMap O R hm
  exact ⟨inferInstance,inferInstance,ht.t2Space,Module.Finite.compactSpace O R,ht.continuous⟩

theorem integral_local [IsDomain R] [IsDedekindDomain R]
    (j : R →+* E) (hj : Function.Injective j)
    (he : ∀ a, j (algebraMap O R a) = algebraMap O E a)
    (hf : Function.Injective (algebraMap O E)) (hc : Continuous (algebraMap O E)) :
    ∃ (_ : TopologicalSpace R) (_ : IsTopologicalRing R) (_ : T2Space R) (_ : CompactSpace R)
      (_ : IsDiscreteValuationRing R), Continuous j ∧ IsLocalHom (algebraMap O R) := by
  obtain ⟨_,_,_,_,ht⟩ := finite_topology j hj he hc
  haveI := compact_local R
  have hi : Function.Injective (algebraMap O R) := fun a b h ↦
    hf ((he a).symm.trans ((congrArg j h).trans (he b)))
  haveI := valuation_of_finite R hi
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ht,?_⟩
  apply ((local_hom_TFAE _).out 0 4).mpr
  exact eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)

end BUFM.Primes.Scaling

end
end


-- Positive.FiniteCoefficientRing
section



/-! # Rings of integers in the finite subextensions -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

structure RingIn (O E : Type u) [CommRing O] [IsLocalRing O] [Field E] [Algebra O E]
    [TopologicalSpace E] (S : Set E) where
  D : Type u
  [ring : CommRing D]
  [domain : IsDomain D]
  [discrete : IsDiscreteValuationRing D]
  [top : TopologicalSpace D]
  [topring : IsTopologicalRing D]
  [haus : T2Space D]
  [compact : CompactSpace D]
  [alg : Algebra O D]
  [localMap : IsLocalHom (algebraMap O D)]
  i : D →+* E
  injective : Function.Injective i
  compatible : ∀ x, i (algebraMap O D x) = algebraMap O E x
  cont : Continuous i
  range : ∀ x, x ∈ Set.range i ↔ x ∈ S ∧ IsIntegral O x

attribute [instance] RingIn.ring RingIn.domain RingIn.discrete RingIn.top RingIn.topring
  RingIn.haus RingIn.compact RingIn.alg RingIn.localMap

theorem ring_in [FiniteDimensional K M] (hf : Function.Injective (algebraMap O E))
    (hc : Continuous (algebraMap O E)) : Nonempty (RingIn O E M) := by
  let A := integralClosure O M
  haveI := IsIntegralClosure.finite O K M A
  haveI := integralClosure.isDedekindDomain O K M
  let v := M.val.restrictScalars O
  let j := v.comp A.val
  have hi : Function.Injective j := fun x y e ↦ Subtype.ext (v.injective e)
  obtain ⟨ht,hr,hs,hd,hl,hj,hh⟩ := integral_local j.toRingHom hi j.commutes hf hc
  refine ⟨{ D := A
            i := j.toRingHom
            injective := hi
            compatible := j.commutes
            cont := hj
            range := ?_ }⟩
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val.property,(isIntegral_algHom_iff v v.injective).mpr y.property⟩
  intro hx
  let a : M := ⟨x,hx.1⟩
  have ha : a ∈ A := (isIntegral_algHom_iff v v.injective).mp hx.2
  exact ⟨⟨a,ha⟩,rfl⟩

end BUFM.Primes.Scaling

end
end


-- Positive.CoefficientFractions
section


/-! # The fraction field and the two affine charts of a finite extension -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

variable [Algebra.IsAlgebraic O E] {M} (B : RingIn O E M)

omit [TopologicalSpace O] [CompactSpace O] [CharZero K] [IsTopologicalRing E] [T2Space E]
    [IsFractionRing O K] in
theorem RingIn.frac (hf : Function.Injective (algebraMap O E)) {x : E} (hx : x ∈ M) :
    ∃ a b, B.i b ≠ 0 ∧ x * B.i b = B.i a := by
  obtain ⟨d,hd,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := O) x).exists_integral_multiple
  rw [Algebra.smul_def] at hi
  have he : algebraMap O E d ∈ M := by
    rw [IsScalarTower.algebraMap_apply O K E]
    exact M.algebraMap_mem _
  obtain ⟨a,ha⟩ := (B.range _).mpr ⟨M.mul_mem he hx,hi⟩
  refine ⟨a,algebraMap O B.D d,?_,?_⟩
  · rw [B.compatible]
    exact (map_ne_zero_iff _ hf).mpr hd
  rw [ha,B.compatible,mul_comm]

omit [TopologicalSpace O] [CompactSpace O] [CharZero K] [IsTopologicalRing E] [T2Space E]
    [IsFractionRing O K] in
theorem RingIn.charts (hf : Function.Injective (algebraMap O E)) {x : E} :
    x ∈ M ↔ x ∈ Set.range B.i ∨ ∃ y, x * B.i y = 1 := by
  constructor
  · intro hx
    obtain ⟨a,b,hb,h⟩ := B.frac hf hx
    obtain ⟨c,hc|hc⟩ := ValuationRing.cond b a
    · left
      refine ⟨c,mul_right_cancel₀ hb ?_⟩
      rw [h,← hc,map_mul,mul_comm]
    · right
      refine ⟨c,mul_right_cancel₀ hb ?_⟩
      rw [mul_right_comm,h,← map_mul,hc,one_mul]
  rintro (hx|⟨y,hy⟩)
  · exact ((B.range x).mp hx).1
  have he : B.i y ∈ M := ((B.range _).mp (Set.mem_range_self y)).1
  rw [show x = (B.i y)⁻¹ from eq_inv_of_mul_eq_one_left hy]
  exact M.inv_mem he

end BUFM.Primes.Scaling

end
end


-- Positive.ClosedCoefficientField
section


/-! # Closedness of finite coefficient fields and the integrality dichotomy -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

variable [Algebra.IsAlgebraic O E] {M} (B : RingIn O E M)

theorem finite_closed (hf : Function.Injective (algebraMap O E))
    (hc : Continuous (algebraMap O E)) (M : IntermediateField K E) [FiniteDimensional K M] :
    IsClosed (M : Set E) := by
  obtain ⟨D⟩ := ring_in M hf hc
  let S := {a : E × D.D | a.1 * D.i a.2 = 1}
  have hs : IsClosed S := isClosed_eq
    (continuous_fst.mul (D.cont.comp continuous_snd)) continuous_const
  have he : (M : Set E) = Set.range D.i ∪ Prod.fst '' S := by
    ext x
    rw [SetLike.mem_coe,D.charts hf]
    exact or_congr_right ⟨fun ⟨y,h⟩ ↦ ⟨(x,y),h,rfl⟩,by
      rintro ⟨⟨x,y⟩,h,rfl⟩
      exact ⟨y,h⟩⟩
  rw [he]
  exact (isCompact_range D.cont).isClosed.union (isClosedMap_fst_of_compactSpace _ hs)

theorem integral_or_inv (K : Type u) [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
    [Algebra K E] [IsScalarTower O K E] [Algebra.IsAlgebraic K E]
    (hf : Function.Injective (algebraMap O E))
    (hc : Continuous (algebraMap O E)) (x : E) :
    IsIntegral O x ∨ IsIntegral O x⁻¹ := by
  let M := IntermediateField.adjoin K {x}
  haveI : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  obtain ⟨D⟩ := ring_in M hf hc
  have hx : x ∈ M := IntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  rcases (D.charts hf).mp hx with h|⟨y,hy⟩
  · exact Or.inl ((D.range x).mp h).2
  right
  rw [show x⁻¹ = D.i y from (inv_eq_of_mul_eq_one_right hy)]
  exact ((D.range _).mp (Set.mem_range_self y)).2

end BUFM.Primes.Scaling

end
end
