import CoreBatch00257
import CoreBatch00113
import CoreBatch00456
import CoreBatch00312
import CoreBatch00280
import Mathlib.LinearAlgebra.Trace
import CoreBatch00414


-- Positive.TheSemilinearFilteredModuleBeforeCoefficientProjection
section


/-! # The semilinear filtered module without a projection to a split factor -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 490000
variable {R : Type v} [Field R] {F : Type u} [Field F] [Algebra R F] {n : ℕ}

structure CoreData (R : Type v) (F : Type u) [Field R] [Field F] [Algebra R F] (n : ℕ) where
  K : Type u
  [fieldK : Field K]
  [overR : Algebra R K]
  [unramified : Normal R K]
  [embed : Algebra K F]
  [inside : IsScalarTower R K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  [incl : IsScalarTower K L F]
  E : Type u
  [fieldE : Field E]
  [base : Algebra R E]
  [finiteE : FiniteDimensional R E]
  [galois : IsGalois R E]
  [containsK : Algebra K E]
  [overK : IsScalarTower R K E]
  [containsL : Algebra L E]
  [viaL : IsScalarTower K L E]
  [coeff : Algebra E F]
  [extension : IsScalarTower R E F]
  [viaE : IsScalarTower L E F]
  V : Type u
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [finite : FiniteDimensional K V]
  dim : finrank K V = finrank R E * n
  σ : K ≃ₐ[R] K
  cyclic : ∀ g : K ≃ₐ[R] K, g ∈ Submonoid.powers σ
  φ : V ≃+ V
  semi : ∀ x z, φ (x • z) = σ x • φ z
  monodromy : V →ₗ[K] V
  act : E → V →ₗ[K] V
  coeff_frob : ∀ b, Function.Commute φ (act b)
  H : Subgroup (E ≃ₐ[R] E)
  γ : H → L ≃+* L
  restricts : ∀ j x, j.val (algebraMap L E x) = algebraMap L E (γ j x)
  op : H → V ≃+ V
  identity : ∀ z, op 1 z = z
  compose : ∀ i j z, op (i*j) z = op i (op j z)
  coeff_op : ∀ i b, Function.Commute (op i) (act b)
  frob : ∀ i, Function.Commute φ (op i)
  mon : ∀ i, Function.Commute monodromy (op i)
  descent : H → (L ⊗[K] V) ≃+ (L ⊗[K] V)
  tensor : ∀ j x z, descent j (x ⊗ₜ[K] z) = γ j x ⊗ₜ[K] op j z
  fil : ℕ → Submodule L (L ⊗[K] V)
  mono : Antitone fil
  stable : ∀ j b z, z ∈ fil j → (act b).baseChange L z ∈ fil j
  preserve : ∀ i j x, descent i x ∈ fil j ↔ x ∈ fil j
  f : ℕ
  residue : 0 < f
  lift : H
  geometric : lift.val.restrictNormal K = (σ ^ f)⁻¹

attribute [instance] CoreData.fieldK CoreData.overR CoreData.unramified CoreData.embed CoreData.inside
  CoreData.fieldL CoreData.extendsK CoreData.over CoreData.incl CoreData.fieldE CoreData.base CoreData.finiteE
  CoreData.galois CoreData.containsK CoreData.overK CoreData.containsL CoreData.viaL CoreData.coeff
  CoreData.extension CoreData.viaE CoreData.add CoreData.moduleV CoreData.finite

end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.PlacingTheSemilinearModuleInACoefficientComponent
section


/-! # Equipping a rational module with a coefficient projection -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient
open Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 490000
variable {R : Type v} [Field R] {F : Type u} [Field F] [Algebra R F] {n : ℕ}

def CoreData.place (P : CoreData R F n) (v : P.V →ₗ[P.K] (Fin n → F))
    (hv : ∀ b z, v (P.act b z) = algebraMap P.E F b • v z) : Source R F n where
  K := P.K
  fieldK := P.fieldK
  overR := P.overR
  unramified := P.unramified
  embed := P.embed
  inside := P.inside
  L := P.L
  fieldL := P.fieldL
  extendsK := P.extendsK
  over := P.over
  incl := P.incl
  E := P.E
  fieldE := P.fieldE
  base := P.base
  finiteE := P.finiteE
  galois := P.galois
  containsK := P.containsK
  overK := P.overK
  containsL := P.containsL
  viaL := P.viaL
  coeff := P.coeff
  extension := P.extension
  viaE := P.viaE
  V := P.V
  add := P.add
  moduleV := P.moduleV
  finite := P.finite
  dim := P.dim
  σ := P.σ
  cyclic := P.cyclic
  φ := P.φ
  semi := P.semi
  monodromy := P.monodromy
  act := P.act
  coeff_frob := P.coeff_frob
  H := P.H
  γ := P.γ
  restricts := P.restricts
  op := P.op
  identity := P.identity
  compose := P.compose
  coeff_op := P.coeff_op
  frob := P.frob
  mon := P.mon
  descent := P.descent
  tensor := P.tensor
  fil := P.fil
  mono := P.mono
  stable := P.stable
  preserve := P.preserve
  f := P.f
  residue := P.residue
  lift := P.lift
  geometric := P.geometric
  read := v
  linear := hv

end BUFM.Periods.Weil.Splitting.Coefficient

end
end


-- Positive.ThePermutationRepresentationOnFiniteSumsOfCosets
section



/-! # The permutation representation of a coset space -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

abbrev Space (F : Type u) (K : Subgroup G) [Field F] := (G ⧸ K) →₀ F

def perm (F : Type u) [Field F] (K : Subgroup G) : G →* End F (Space F K) where
  toFun g := Finsupp.lmapDomain F F (fun a : G ⧸ K ↦ g • a)
  map_one' := by
    apply Finsupp.lhom_ext
    intro a b
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,one_smul]
    rfl
  map_mul' := by
    intro g h
    apply Finsupp.lhom_ext
    intro a b
    simp only [Module.End.mul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,mul_smul]

theorem perm_single (g : G) (a : G ⧸ K) (b : F) :
    perm F K g (Finsupp.single a b) = Finsupp.single (g • a) b :=
  Finsupp.mapDomain_single

abbrev Spheres (F : Type u) [Field F] (K : Subgroup G) :=
  FixSpace ((perm F K).comp K.subtype)

def evaluate (r : G →* End F V) (K : Subgroup G) (x : V) :
    Space F K →ₗ[F] V :=
  Finsupp.linearCombination F fun t : G ⧸ K ↦ r t.out x

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.EvaluationOnAFixedVectorIntertwinesTheGroupAction
section


/-! # Equivariance of evaluation on invariant vectors -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

theorem at_mk (hx : x ∈ FixSpace (r.comp K.subtype)) (g : G) :
    r (Quotient.out (g : G ⧸ K)) x = r g x := by
  let h : G := (g : G ⧸ K).out
  have hk : g⁻¹ * h ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  have he : r (g⁻¹ * h) x = x := hx ⟨_,hk⟩
  simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] using congrArg (r g) he

theorem evaluate_single (hx : x ∈ FixSpace (r.comp K.subtype)) (g : G) (b : F) :
    evaluate r K x (Finsupp.single (g : G ⧸ K) b) = b • r g x := by
  rw [evaluate,Finsupp.linearCombination_single,at_mk hx]

theorem evaluate_perm (hx : x ∈ FixSpace (r.comp K.subtype)) (g : G) (b : Space F K) :
    evaluate r K x (perm F K g b) = r g (evaluate r K x b) := by
  have he : (evaluate r K x).comp (perm F K g) = (r g).comp (evaluate r K x) := by
    apply Finsupp.lhom_ext
    intro a t
    induction a using QuotientGroup.induction_on with
    | _ k =>
      rw [LinearMap.comp_apply,LinearMap.comp_apply,perm_single,evaluate_single hx]
      change evaluate r K x (Finsupp.single ((g*k : G) : G ⧸ K) t) = _
      rw [evaluate_single hx,map_mul,map_smul,Module.End.mul_apply]
  exact LinearMap.congr_fun he b

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.NaturalityOfTheCosetOperator
section


/-! # Linearity and naturality of a finite sum of translations -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

theorem evaluate_map {s : G →* End F W} (f : V →ₗ[F] W)
    (h : ∀ g x, f (r g x) = s g (f x)) (x : V) (b : Space F K) :
    f (evaluate r K x b) = evaluate s K (f x) b := by
  have ht : f.comp (evaluate r K x) = evaluate s K (f x) := by
    apply Finsupp.lhom_ext
    intro a t
    rw [evaluate,evaluate,LinearMap.comp_apply,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,map_smul,h]
  exact LinearMap.congr_fun ht b

theorem evaluate_smul (r : G →* End F V) (c : F) (x : V) (b : Space F K) :
    evaluate r K (c • x) b = c • evaluate r K x b := by
  symm
  exact evaluate_map (r:=r) (s:=r) (c • LinearMap.id) (fun g v ↦ (map_smul (r g) c v).symm) x b

def act (r : G →* End F V) (b : Space F K) : End F V where
  toFun x := evaluate r K x b
  map_add' x y := by
    have he : evaluate r K (x+y) = evaluate r K x + evaluate r K y := by
      apply Finsupp.lhom_ext
      intro a t
      simp only [evaluate,Finsupp.linearCombination_single,LinearMap.add_apply,map_add,smul_add]
    rw [he,LinearMap.add_apply]
  map_smul' c x := evaluate_smul r c x b

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.CentralSphericalFunctionsCommuteOnTheFixedSpace
section


/-! # Centrality tested on the one coset representation -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

def Central (b : Spheres F K) : Prop :=
  ∀ a : Spheres F K, evaluate (perm F K) K a.val b.val = evaluate (perm F K) K b.val a.val

theorem central_eval {b : Spheres F K} (hb : Central b)
    (hx : x ∈ FixSpace (r.comp K.subtype)) (a : Spheres F K) :
    act r b.val (evaluate r K x a.val) = evaluate r K (act r b.val x) a.val := by
  change evaluate r K (evaluate r K x a.val) b.val =
    evaluate r K (evaluate r K x b.val) a.val
  rw [← evaluate_map _ (evaluate_perm hx),← evaluate_map _ (evaluate_perm hx),hb a]

theorem central_scalar {b : Spheres F K} (hb : Central b)
    (hx : x ∈ FixSpace (r.comp K.subtype)) (he : act r b.val x = c • x)
    (a : Spheres F K) :
    act r b.val (evaluate r K x a.val) = c • evaluate r K x a.val := by
  rw [central_eval hb hx,he,evaluate_smul]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.SmoothnessOfTheCosetRepresentationUnderTheCompactOpenSubgroup
section



/-! # Finite orbits for the restriction to the compact subgroup -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

theorem smooth [TopologicalSpace G] [IsTopologicalGroup G] (F : Type u) [Field F]
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) :
    Smooth ((perm F K).comp K.subtype) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨⊤,inferInstance,fun g _ ↦ map_zero _⟩
  | add x y hx hy =>
    obtain ⟨A,fa,ha⟩ := hx
    obtain ⟨B,fb,hb⟩ := hy
    exact ⟨A ⊓ B,inferInstance,fun g hg ↦ by rw [map_add,ha g hg.1,hb g hg.2]⟩
  | single a b =>
    induction a using QuotientGroup.induction_on with
    | _ k =>
      let f := (MulAut.conj k⁻¹).toMonoidHom.comp K.subtype
      let U := K.comap f
      have hU : IsOpen (U : Set K) := by
        apply ho.preimage (f:=f)
        change Continuous (fun u : K ↦ k⁻¹ * u.val * (k⁻¹)⁻¹)
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const
      haveI := U.quotient_finite_of_isOpen hU
      refine ⟨U,Subgroup.finiteIndex_of_finite_quotient,fun g hg ↦ ?_⟩
      have hg' : k⁻¹ * g.val * (k⁻¹)⁻¹ ∈ K := hg
      rw [inv_inv,mul_assoc] at hg'
      have he : g.val • (k : G ⧸ K) = (k : G ⧸ K) :=
        (QuotientGroup.eq.mpr hg').symm
      rw [MonoidHom.comp_apply,perm_single,Subgroup.subtype_apply,he]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheCosetEvaluationsOfTheUnmarkedTranslationsGenerate
section



/-! # One invariant vector generates through all the complementary translations -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

def move (q : Selector H G) (R : H →* End F V) (K : Subgroup G) (x : V) (z : H) :
    Space F K →ₗ[F] V :=
  (R (q.side z)).comp (evaluate (R.comp q.inl) K x)

theorem move_generates (q : Selector H G) (hs : ∀ U, Preserved R U → U = ⊥ ∨ U = ⊤)
    (hx : x ∈ FixSpace ((R.comp q.inl).comp K.subtype)) (hn : x ≠ 0) :
    Generated (move q R K x) := by
  let D := Submodule.span F (Set.range fun h ↦ R h x)
  have hd : Preserved R D := by
    intro g
    suffices D ≤ D.comap (R g) from fun _ hw ↦ this hw
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.mem_comap.mpr
    exact Submodule.subset_span ⟨g*a,by simp only [map_mul,Module.End.mul_apply]⟩
  have hx' : x ∈ D := Submodule.subset_span ⟨1,by simp⟩
  have ht : D = ⊤ := (hs D hd).resolve_left (by
    intro h
    rw [h] at hx'
    exact hn hx')
  apply top_unique
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  refine Submodule.subset_span ⟨z,Finsupp.single (q.out z : G ⧸ K) 1,?_⟩
  rw [move,LinearMap.comp_apply,evaluate_single hx,one_smul,MonoidHom.comp_apply,
    ← Module.End.mul_apply,← map_mul,q.factor]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.AveragingTheTranslatedCosetEvaluations
section


/-! # Generation of the fixed subspace by spherical vectors -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

theorem side_intertwines (q : Selector H G) (R : H →* End F V) (z : H) (g : G) (v : V) :
    R (q.side z) (R.comp q.inl g v) = R.comp q.inl g (R (q.side z) v) := by
  rw [MonoidHom.comp_apply,← Module.End.mul_apply,← Module.End.mul_apply,
    ← map_mul,← map_mul,(q.commute g z).eq]

theorem move_fixed [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G]
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (q : Selector H G) (hs : ∀ U, Preserved R U → U = ⊥ ∨ U = ⊤)
    (hx : x ∈ FixSpace ((R.comp q.inl).comp K.subtype)) (hn : x ≠ 0) :
    fixedImages (move q R K x) ((perm F K).comp K.subtype) =
      FixSpace ((R.comp q.inl).comp K.subtype) := by
  apply generates_fixed (smooth F ho hc) (move_generates q hs hx hn)
  intro z g b
  rw [move,LinearMap.comp_apply,LinearMap.comp_apply,MonoidHom.comp_apply,
    evaluate_perm hx,side_intertwines]
  rfl

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.OneSphericalEigenvectorDeterminesTheActionOnAllInvariantVectors
section


/-! # A single eigenvector determines the central spherical action -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

theorem scalar_on_invariants [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G]
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (q : Selector H G) (hs : ∀ U, Preserved R U → U = ⊥ ∨ U = ⊤)
    (hx : x ∈ FixSpace ((R.comp q.inl).comp K.subtype)) (hn : x ≠ 0)
    {b : Spheres F K} (hb : Central b) (he : act (R.comp q.inl) b.val x = c • x)
    (y : V) (hy : y ∈ FixSpace ((R.comp q.inl).comp K.subtype)) :
    act (R.comp q.inl) b.val y = c • y := by
  rw [← move_fixed ho hc q hs hx hn] at hy
  unfold fixedImages at hy
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero,smul_zero]
  | add x y _ _ hx' hy' => rw [map_add,hx',hy',smul_add]
  | smul a v _ ih => rw [map_smul,ih,smul_comm]
  | mem w hw =>
    obtain ⟨z,a,ha,rfl⟩ := hw
    let r := R.comp q.inl
    have h₁ := central_scalar hb hx he ⟨a,ha⟩
    have h₂ := evaluate_map (s:=r) _ (side_intertwines q R z) (evaluate r K x a) b.val
    change act r b.val (R (q.side z) (evaluate r K x a)) = _
    change R (q.side z) (act r b.val (evaluate r K x a)) =
      act r b.val (R (q.side z) (evaluate r K x a)) at h₂
    rw [← h₂]
    change act r b.val (evaluate r K x a) = _ at h₁
    rw [h₁,map_smul]
    rfl

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.RightCosetRepresentativesForTheSphericalAction
section


/-! # The group algebra expressions for a spherical element -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

def representatives (b : Space F K) : G →₀ F :=
  b.mapDomain Quotient.out

theorem as_sum (r : G →* End F V) (x : V) (b : Space F K) :
    (representatives b).sum (fun g t ↦ t • r g x) = act r b x := by
  change Finsupp.linearCombination F (fun g ↦ r g x)
    (Finsupp.mapDomain Quotient.out b) = evaluate r K x b
  rw [Finsupp.linearCombination_mapDomain]
  rfl

theorem as_map {s : G →* End F W} (f : V →ₗ[F] W)
    (h : ∀ g x, f (r g x) = s g (f x)) (x : V) (b : Space F K) :
    f (act r b x) = act s b (f x) :=
  evaluate_map f h x b

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.AHeckeEigenvalueSurvivesANonzeroLocalMap
section


/-! # Transport of the spherical eigenvector along a local embedding -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}

def HasEigen (r : G →* End F V) (b : Spheres F K) (c : F) : Prop :=
  ∃ x : V, x ≠ 0 ∧ x ∈ FixSpace (r.comp K.subtype) ∧ act r b.val x = c • x

theorem HasEigen.transport {s : G →* End F W} {b : Spheres F K}
    (hs : ∀ N, Preserved r N → N = ⊥ ∨ N = ⊤)
    (hf : HasLocalMap r s) (h : HasEigen r b c) : HasEigen s b c := by
  obtain ⟨f,hn,he⟩ := hf
  have hk : Preserved r (LinearMap.ker f) := by
    intro g v hv
    rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hv,map_zero]
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp
    ((hs _ hk).resolve_right (fun ht ↦ hn (LinearMap.ker_eq_top.mp ht)))
  obtain ⟨x,hx,hk',hw⟩ := h
  refine ⟨f x,fun h0 ↦ hx (hi (h0.trans (map_zero f).symm)),?_,?_⟩
  · intro g
    rw [MonoidHom.comp_apply,← he]
    exact congrArg f (hk' g)
  · rw [← as_map _ he,hw,map_smul]

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.RestrictionOfASphericalOperatorToTheFixedSubspace
section



/-! # The trace of a bi-invariant function on the fixed space -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

theorem act_mem_fixed (b : Spheres F K) (hx : x ∈ FixSpace (r.comp K.subtype)) :
    act r b.val x ∈ FixSpace (r.comp K.subtype) := by
  intro g
  change r g.val (evaluate r K x b.val) = evaluate r K x b.val
  rw [← evaluate_perm hx]
  exact congrArg (evaluate r K x) (b.prop g)

def onFixed (r : G →* End F V) (b : Spheres F K) :
    End F (FixSpace (r.comp K.subtype)) :=
  (act r b.val).restrict (fun _ hx ↦ act_mem_fixed b hx)

def sphericalTrace (r : G →* End F V) (b : Spheres F K) : F :=
  LinearMap.trace F (FixSpace (r.comp K.subtype)) (onFixed r b)

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.FromTheSphericalTraceOnALineToAnEigenvector
section


/-! # The trace on a one-dimensional fixed space determines the eigenvalue -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

theorem on_line (h : finrank F V = 1) (T : End F V) :
    T = LinearMap.trace F V T • LinearMap.id := by
  have hp : 0 < finrank F V := by omega
  letI := Module.finite_of_finrank_pos hp
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hall := (finrank_eq_one_iff_of_nonzero' x hx).mp h
  obtain ⟨c,hc⟩ := hall (T x)
  have he : T = c • LinearMap.id := by
    ext v
    obtain ⟨a,rfl⟩ := hall v
    rw [map_smul,← hc,LinearMap.smul_apply,LinearMap.id_apply,smul_comm]
  rw [he,map_smul,LinearMap.trace_id,h,Nat.cast_one,smul_eq_mul,mul_one]

theorem eigen_of_trace (h : finrank F (FixSpace (r.comp K.subtype)) = 1)
    (ht : sphericalTrace r b = c) : HasEigen r b c := by
  have hp : 0 < finrank F (FixSpace (r.comp K.subtype)) := by omega
  letI := Module.finite_of_finrank_pos hp
  haveI : Nontrivial (FixSpace (r.comp K.subtype)) := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : FixSpace (r.comp K.subtype))
  refine ⟨x.val,fun e ↦ hx (Subtype.ext e),x.prop,?_⟩
  have hh := on_line h (onFixed r b)
  rw [← ht]
  exact congrArg Subtype.val (LinearMap.congr_fun hh x)

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.TheSphericalElementOfAnActualFiniteDoubleCoset
section



/-! # The double coset as a spherical vector in the permutation representation -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

def origin (F : Type u) [Field F] (K : Subgroup G) : Space F K :=
  Finsupp.single ((1 : G) : G ⧸ K) 1

theorem origin_fixed (F : Type u) [Field F] (K : Subgroup G) :
    Fixed (perm F K) K (origin F K) := by
  intro k
  rw [origin,perm_single]
  change Finsupp.single (((k.val * 1 : G) : G ⧸ K)) (1:F) = _
  have h : ((k.val * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
    QuotientGroup.eq.mpr (by simp)
  rw [h]

def doubleCoset (F : Type u) [Field F] (R : OrdinaryReps K s I) : Spheres F K :=
  let h : PositiveStep K K K s :=
    ⟨le_rfl,le_rfl,fun a ↦ ⟨a,1,by simp⟩,fun _ b _ ↦ b.property⟩
  ⟨positiveSum (perm F K) R (origin F K),preserves h R (origin_fixed F K)⟩

end BUFM.Jacquet.CosetSpace

end
end


-- Positive.EvaluatingTheSphericalElementAtAnyHyperspecialVector
section


/-! # Action of the double coset on every fixed vector -/
noncomputable section
namespace BUFM.Jacquet.CosetSpace
open Module
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 410000
variable {F G H V W : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K : Subgroup G} {r : G →* Module.End F V} {R : H →* Module.End F V}
    {x : V} {c : F}


variable {b : Spheres F K}

open Control Control.Common PositiveBG.SinglePlace.OrdinaryOperators
variable {s : G} {I : Type u} [Fintype I]

theorem evaluate_origin (hx : x ∈ FixSpace (r.comp K.subtype)) :
    evaluate r K x (origin F K) = x := by
  rw [origin,evaluate_single hx,one_smul,map_one]
  rfl

theorem doubleCoset_action (R : OrdinaryReps K s I)
    (hx : x ∈ FixSpace (r.comp K.subtype)) :
    act r (doubleCoset F R).val x = (∑ i, r (R.line i)) x := by
  change evaluate r K x (positiveSum (perm F K) R (origin F K)) = _
  rw [positiveSum,LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evaluate_perm hx,evaluate_origin hx]

end BUFM.Jacquet.CosetSpace

end
end
