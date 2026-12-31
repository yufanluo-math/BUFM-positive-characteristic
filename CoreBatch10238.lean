import WeightEvaluation
import CoreBatch10062
import CoreBatch00332
import CoreBatch00113
import CoreBatch10215
import CoreBatch00301
import CoreBatch00295


-- WeightSurjective
section



/-! # The evaluation epimorphisms and their canonical transitions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases.Coordinates
open IsLocalRing Patch.Coefficients Diagonal MvPowerSeries
universe u
set_option maxHeartbeats 1600000
variable {O σ : Type u} [CommRing O] [Fintype σ] [DecidableEq σ] {d m : ℕ}

theorem generators [NeZero m] (g : GroupOf σ m) :
    (∏ i, generator m i ^ (g i).toAdd.val) = g := by
  funext i
  rw [Finset.prod_apply,Finset.prod_eq_single i]
  · rw [Pi.pow_apply]
    apply Multiplicative.toAdd.injective
    simp [generator]
  · intro j _ hij
    rw [Pi.pow_apply]
    have hz : generator m j i = (1 : Multiplicative (ZMod m)) := by
      unfold generator
      rw [if_neg (Ne.symm hij)]
      rfl
    rw [hz,one_pow]
  · simp

structure Tests (f : MvPowerSeries σ O →+* MonoidAlgebra O (GroupOf σ m)) : Prop where
  coeff (x : O) : f (C σ O x) = inc O _ x
  axis (i : σ) : f (X i) = of O _ (generator m i) - 1

variable {f : MvPowerSeries σ O →+* MonoidAlgebra O (GroupOf σ m)}
    {e : MvPowerSeries σ O →+* MonoidAlgebra O (GroupOf σ d)}

theorem Tests.onto [NeZero m] (h : Tests f) : Function.Surjective f := by
  have hg (g : GroupOf σ m) : of O _ g ∈ f.range := by
    rw [← generators g, map_prod]
    apply Subring.prod_mem
    intro i _
    rw [map_pow]
    apply f.range.pow_mem
    exact ⟨X i + 1,by rw [map_add,h.axis,map_one,sub_add_cancel]⟩
  intro x
  change x ∈ f.range
  induction x using GroupRing.by_singles with
  | zero => exact f.range.zero_mem
  | add x y hx hy => exact f.range.add_mem hx hy
  | one g r =>
    have hx := f.range.mul_mem (show inc O _ r ∈ f.range from ⟨C _ _ r,h.coeff _⟩) (hg g)
    change MonoidAlgebra.single 1 r * MonoidAlgebra.single g (1 : O) ∈ f.range at hx
    rwa [MonoidAlgebra.single_mul_single,one_mul,mul_one] at hx

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

theorem Tests.compatible [NeZero d] [IsLocalRing (MonoidAlgebra O (GroupOf σ d))]
    (h : Tests f) (k : Tests e) (a : d ∣ m) :
    (MonoidAlgebra.mapDomainRingHom O (reductionMap σ a)).comp f = e := by
  let B := MonoidAlgebra O (GroupOf σ d)
  haveI := local_complete (finite_inc (O:=O) (Δ:=GroupOf σ d))
  apply RingHom.ext
  intro x
  apply Patch.eq_of_precisions (maximalIdeal B)
  intro n
  refine Ideal.Quotient.eq.mpr (Series.compare_hom _ _ ?_ ?_ ?_ n x)
  · intro r
    rw [RingHom.comp_apply,h.coeff,k.coeff]
    change Finsupp.mapDomain (reductionMap σ a) (Finsupp.single 1 r) = Finsupp.single 1 r
    rw [Finsupp.mapDomain_single,map_one]
  · intro i
    rw [RingHom.comp_apply,h.axis,k.axis,map_sub,map_one]
    congr 1
    change Finsupp.mapDomain (reductionMap σ a) (Finsupp.single (generator m i) (1 : O)) =
      Finsupp.single (generator d i) (1 : O)
    rw [Finsupp.mapDomain_single,reduce_basis]
  · intro i
    rw [k.axis]
    exact variable_mem _
end BUFM.InverseBases.Coordinates
end
#print axioms BUFM.InverseBases.Coordinates.Tests.onto
#print axioms BUFM.InverseBases.Coordinates.Tests.compatible




end


-- WeightReturn
section


/-! # Separation by the finite diagonal groups -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases.Coordinates
open IsLocalRing Patch Patch.Coefficients Diagonal MvPowerSeries Polar
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 241000
variable {O σ : Type u} [CommRing O] [Fintype σ] [DecidableEq σ] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]

local notation "P" => MvPowerSeries σ O
local notation "baseI" => maximalIdeal P

omit [Fintype σ] [DecidableEq σ] in
theorem axis_mem (i : σ) : X i ∈ baseI := by
  change ¬ IsUnit _
  intro h
  have hh := h.map (constantCoeff (σ:=σ) (R:=O))
  rw [constantCoeff_X] at hh
  exact hh.ne_zero rfl

theorem Tests.returns (n : ℕ)
    {f : P →+* MonoidAlgebra O (GroupOf σ (p^(2*n)))}
    (h : Tests f) :
    ∃ g : MonoidAlgebra O (GroupOf σ (p^(2*n))) →+* (P ⧸ baseI^n),
      g.comp f = πn baseI n := by
  let q := πn baseI n
  haveI : CharP (ResidueField P) p := res_char (p:=p) (constantCoeff σ O)
  have hp : (p : (P ⧸ baseI^n)) ^ n = 0 := by
    rw [← map_natCast q,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow
      ((residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero _ p])) _)
  let t (i : σ) := 1 + q (X i)
  have ht (i : σ) : t i ^ (p^(2*n)) = 1 := by
    apply Precision.substitute (le_refl _) hp
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (axis_mem i) n)
  let g := extend (q.comp (C σ O)) (character t ht)
  refine ⟨g,?_⟩
  have a (x : O) : (g.comp f) (C σ O x) = q (C σ O x) := by
    rw [RingHom.comp_apply,h.coeff]
    exact extend_inc _ _ _
  have b (i : σ) : (g.comp f) (X i) = q (X i) := by
    rw [RingHom.comp_apply,h.axis,map_sub,map_one]
    dsimp only [g]
    rw [extend_of,at_generator]
    exact add_sub_cancel_left 1 _
  apply RingHom.ext
  intro x
  have hh := Series.compare_hom _ _ a b (J:=Ideal.map q baseI)
    (fun i ↦ Ideal.mem_map_of_mem _ (axis_mem i)) n x
  dsimp only [q] at hh
  rwa [Series.nil_layer,Ideal.mem_bot,sub_eq_zero] at hh

end BUFM.InverseBases.Coordinates
end
#print axioms BUFM.InverseBases.Coordinates.Tests.returns




end


-- WeightLimit
section



/-! # Comparing a local ring with the limit of its quotients -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases.Coordinates
open IsLocalRing Polar Patch
universe u
set_option maxHeartbeats 2100000
variable {A : Type u} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    {B : ℕ → Type u} [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (B i)] [∀ i, IsHausdorff (maximalIdeal (B i)) (B i)]
    (q : ∀ i, B (i+1) →+* B i) (f : ∀ i, A →+* B i)

theorem limit_equiv (onto : ∀ i, Function.Surjective (f i))
    (compat : ∀ i, (q i).comp (f (i+1)) = f i)
    (back : ∀ n, ∃ g : B (2*n) →+* Lower (maximalIdeal A) n,
      g.comp (f (2*n)) = πn (maximalIdeal A) n) :
    ∃ e : A ≃+* scalars q, ∀ i a, (e a).1 i = f i a := by
  let F : A →+* scalars q :=
    { toFun := fun a ↦ ⟨fun i ↦ f i a,fun i ↦ DFunLike.congr_fun (compat i) a⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (f i))
      map_one' := Subtype.ext (funext fun i ↦ map_one (f i))
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (f i) x y)
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (f i) x y) }
  let J := maximalIdeal A
  have ret (i : ℕ) (x y : A) (h : f (2*i) x = f (2*i) y) : πn J i x = πn J i y := by
    obtain ⟨g,hg⟩ := back i
    dsimp only [J]
    rw [← hg,RingHom.comp_apply,RingHom.comp_apply,h]
  have inj : Function.Injective F := by
    intro x y h
    exact eq_of_precisions J fun i ↦ ret _ _ _ (congrArg (fun t : scalars q ↦ t.1 (2*i)) h)
  have sur : Function.Surjective F := by
    intro z
    choose x hx using fun i ↦ onto i (z.1 i)
    have down (i j : ℕ) (hij : i ≤ j) : f i (x j) = z.1 i := by
      suffices H : ∀ a, f j a = z.1 j → f i a = z.1 i from H _ (hx j)
      induction j, hij using Nat.le_induction with
      | base => exact fun _ h ↦ h
      | succ j hj ih =>
        intro a ha
        apply ih a
        rw [← compat j,RingHom.comp_apply,ha,z.2 j]
    have h (m n : ℕ) (hmn : m ≤ n) :
        lower J hmn (πn J n (x (2*n))) = πn J m (x (2*m)) := by
      rw [show lower J hmn (πn J n (x (2*n))) = πn J m (x (2*n)) from
        Ideal.Quotient.factor_mk _ _]
      exact ret m _ _ ((down _ _ (Nat.mul_le_mul_left 2 hmn)).trans (hx _).symm)
    obtain ⟨a,ha⟩ := lift_entries J (fun n ↦ πn J n (x (2*n))) (fun hmn ↦ h _ _ hmn)
    refine ⟨a,Subtype.ext (funext fun i ↦ ?_)⟩
    change f i a = z.1 i
    haveI := IsLocalHom.of_surjective (f i) (onto i)
    have localMap : Ideal.map (f i) J ≤ maximalIdeal (B i) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change ¬ IsUnit (f i r)
      exact fun hu ↦ hr (isUnit_of_map_unit (f i) r hu)
    apply eq_of_precisions (maximalIdeal (B i))
    intro k
    let n := i+k
    rw [← down i (2*n) (by dsimp [n];omega)]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have hs : Ideal.map (f i) (J^n) ≤ maximalIdeal (B i)^k := by
      rw [Ideal.map_pow]
      exact (Ideal.pow_right_mono localMap (n:=n)).trans (Ideal.pow_le_pow_right (by dsimp [n];omega))
    exact hs (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (ha n)))
  exact ⟨RingEquiv.ofBijective F ⟨inj,sur⟩,fun _ _ ↦ rfl⟩

end BUFM.InverseBases.Coordinates
end
#print axioms BUFM.InverseBases.Coordinates.limit_equiv



end


-- WeightParameters
section




/-! # Explicit weight parameters for all primes -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases.Coordinates
open IsLocalRing Diagonal GroupRing
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000
variable (O σ : Type u) [CommRing O] [Fintype σ] [DecidableEq σ] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]

abbrev drop (i : ℕ) : GroupOf σ (p^(i+1)) →* GroupOf σ (p^i) :=
  reductionMap σ (pow_dvd_pow p (Nat.le_succ i))

abbrev levels (i : ℕ) := MonoidAlgebra O (GroupOf σ (p^i))
abbrev weights := Weight (G:=fun i ↦ GroupOf σ (p^i)) O (drop σ p)
abbrev proj (i : ℕ) :=
  atRing (R:=levels O σ p) (change (G:=fun i ↦ GroupOf σ (p^i)) O (drop σ p)) i

theorem parameters :
    ∃ e : MvPowerSeries σ O ≃+* weights O σ p,
      ∀ i, Tests ((proj O σ p i).comp e.toRingHom) := by
  haveI : ∀ i, IsLocalRing (levels O σ p i) := fun i ↦
    Control.group_local (p:=p) Control.Cover.power_diagonal O
  haveI : ∀ i, IsAdicComplete (maximalIdeal (levels O σ p i)) (levels O σ p i) :=
    fun i ↦ local_complete (finite_inc (O:=O) (Δ:=GroupOf σ (p^i)))
  haveI := Series.Filtration.series_complete (σ:=σ) (A:=O)
  have h (i : ℕ) : ∃ f : MvPowerSeries σ O →+* levels O σ p i, Tests f := by
    obtain ⟨f,a,b⟩ := evaluation (O:=O) (generator (p^i) (α:=σ))
    exact ⟨f,a,b⟩
  choose f hf using h
  obtain ⟨e,he⟩ := limit_equiv (B:=levels O σ p)
    (change (G:=fun i ↦ GroupOf σ (p^i)) O (drop σ p)) f (fun i ↦ (hf i).onto)
    (fun i ↦ (hf (i+1)).compatible (hf i) (pow_dvd_pow p (Nat.le_succ i)))
    (fun i ↦ (hf _).returns i)
  refine ⟨e,fun i ↦ ?_⟩
  have eq : (proj O σ p i).comp e.toRingHom = f i := RingHom.ext (he i)
  rw [eq]
  exact hf i

end BUFM.InverseBases.Coordinates
end
#print axioms BUFM.InverseBases.Coordinates.parameters


end


-- InverseBasesOrdinary
section



/-! # Proposition 13.3 for a fixed auxiliary group

Use the actual ordinary summation maps and undo a change in the
lower triangular depth before passing to the inverse limit. Separate
the fixed group from the weight quotients, including on scalars.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    {R : Representatives A I} {Δ X : ℕ → Type u} [∀ i, CommGroup (Δ i)]
    [∀ i, Finite (Δ i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {D : Type u} [CommGroup D] [Finite D] [∀ i, MulAction (Δ i × D) (X i)]


open InverseBases InverseBases.GroupRing

theorem product_primary {G D : Type u} [CommGroup G] [CommGroup D]
    (p : ℕ) (hg : ∀ g : G, ∃ n : ℕ, g^(p^n) = 1)
    (hd : ∀ d : D, ∃ n : ℕ, d^(p^n) = 1) (x : G × D) :
    ∃ n : ℕ, x^(p^n) = 1 := by
  obtain ⟨i,hi⟩ := hg x.1
  obtain ⟨j,hj⟩ := hd x.2
  refine ⟨i+j,Prod.ext ?_ ?_⟩
  · change (MonoidHom.fst G D) (x^(p^(i+j))) = 1
    rw [map_pow,pow_add,pow_mul]
    exact (congrArg (· ^ (p^j)) hi).trans (one_pow _)
  · change (MonoidHom.snd G D) (x^(p^(i+j))) = 1
    rw [map_pow,add_comm i j,pow_add,pow_mul]
    exact (congrArg (· ^ (p^i)) hj).trans (one_pow _)

theorem fixed_surjective {G H D : Type u} [CommGroup G] [CommGroup H] [CommGroup D]
    {q : G →* H} (hq : Function.Surjective q) :
    Function.Surjective (q.prodMap (MonoidHom.id D)) := by
  rintro ⟨g,d⟩
  obtain ⟨a,rfl⟩ := hq g
  exact ⟨(a,d),rfl⟩

/-- Take D to be the product at R and Q, or just the product at R.
The last specialization in Over is the actual tensor map induced by
projection, not a comparison of ranks. -/
theorem ordinary_weights (L : GoodLabels I O) (S : ∀ i, Site R O (Δ i × D) (X i))
    (q : ∀ i, Δ (i+1) →* Δ i)
    (B : ∀ i, Link (S i) (S (i+1)) ((q i).prodMap (MonoidHom.id D)))
    (hp : ∀ i, ∀ g : Δ i, ∃ n : ℕ, g^(p^n) = 1)
    (hd : ∀ d : D, ∃ n : ℕ, d^(p^n) = 1)
    (hq : ∀ i, Function.Surjective (q i)) :
    Over (R := fun i ↦ MonoidAlgebra O (Δ i × D)) (M := fun i ↦ (S i).M L)
      (fixed O D q) (fun i ↦ (B i).transition L) (comparison O D q) := by
  have h := control (Δ:=fun i ↦ Δ i × D) (X:=X) (p:=p) L S
    (fun i ↦ (q i).prodMap (MonoidHom.id D)) B (fun i ↦ product_primary p (hp i) hd)
    (fun i ↦ fixed_surjective (hq i))
  exact h.over (comparison O D q)

end BUFM.Control.FixedDepth
end

#print axioms BUFM.Control.FixedDepth.ordinary_weights


end


-- InverseBasesAdelic
section



/-! # Fixed factors in the adelic ordinary tower -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
namespace BUFM.Control.FixedDepth
open Adeles Adeles.CompactPoints Common TriangularLevel
universe u
variable {A I Γ Δ X Y O : Type u} [CommRing O] [CommGroup Γ] [CommGroup Δ]
    [MulAction Γ X] [MulAction Δ Y] {D : CompactPoints A}
    {U V : Subgroup D.H} {ψ : V →* Γ} {χ : U →* Δ} {q : Δ →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {e : D.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

open InverseBases InverseBases.GroupRing
section
variable [Fintype C.V] [IsLocalRing O] [IsNoetherianRing O] [Finite (IsLocalRing.ResidueField O)]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p]
    {G H : ℕ → Type u} [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [Finite Γ]
    [∀ i, MulAction (G i × Γ) (H i)]

theorem adelic_weights (L : GoodLabels I O) (S : ∀ i, Site R O (G i × Γ) (H i))
    (q : ∀ i, G (i+1) →* G i)
    (J : ∀ i, Ray D e (S i)) (d : ∀ i, Refinement (J i) (J (i+1)) ((q i).prodMap (MonoidHom.id Γ)))
    (reps : Lists (allFactors C.N) C.s R.positive)
    (hp : ∀ i, ∀ g : G i, ∃ n : ℕ, g^(p^n) = 1)
    (hd : ∀ d : Γ, ∃ n : ℕ, d^(p^n) = 1)
    (hq : ∀ i, Function.Surjective (q i)) :
    ∃ B : ∀ i, Link (S i) (S (i+1)) ((q i).prodMap (MonoidHom.id Γ)),
      Over (R := fun i ↦ MonoidAlgebra O (G i × Γ)) (M := fun i ↦ (S i).M L)
        (fixed O Γ q) (fun i ↦ (B i).transition L) (comparison O Γ q) := by
  let B := fun i ↦ Classical.choice ((d i).link reps (fixed_surjective (hq i)))
  exact ⟨B,ordinary_weights (Δ:=G) (X:=H) (p:=p) L S q B hp hd hq⟩

end
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.adelic_weights



end


-- WeightFixed
section



/-! # The power-series weight algebra with a fixed group of diamond operators -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.InverseBases.Coordinates
open IsLocalRing Diagonal GroupRing Patch.Coefficients
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
open scoped Classical

variable {A B : Type u} [CommRing A] [CommRing B] (D : Type u) [CommGroup D]

def mapBase (f : A →+* B) : MonoidAlgebra A D →+* MonoidAlgebra B D :=
  extend ((inc B D).comp f) (of B D)

theorem at_base (f : A →+* B) (x : MonoidAlgebra A D) (d : D) :
    mapBase D f x d = f (x d) := by
  induction x using by_singles with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    change mapBase D f x d + mapBase D f y d = f (x d + y d)
    rw [map_add,hx,hy]
  | one g r =>
    have h : mapBase D f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) := by
      have hx (a : A) : MonoidAlgebra.single g a = inc A D a * of A D g := by
        change _ = MonoidAlgebra.single (1 : D) a * MonoidAlgebra.single g 1
        rw [MonoidAlgebra.single_mul_single,one_mul,mul_one]
      rw [hx,map_mul,mapBase,extend_inc,extend_of,RingHom.comp_apply]
      change MonoidAlgebra.single (1 : D) (f r) * MonoidAlgebra.single g 1 = _
      rw [MonoidAlgebra.single_mul_single,one_mul,mul_one]
    rw [h]
    change Finsupp.single g (f r) d = f (Finsupp.single g r d)
    rw [Finsupp.single_apply,Finsupp.single_apply,apply_ite f,map_zero]

def group_change (e : A ≃+* B) : MonoidAlgebra A D ≃+* MonoidAlgebra B D where
  __ := mapBase D e.toRingHom
  invFun := mapBase D e.symm.toRingHom
  left_inv := fun x ↦ by
    apply MonoidAlgebra.ext
    intro d
    change mapBase D _ (mapBase D e.toRingHom x) d = _
    rw [at_base,at_base]
    exact e.symm_apply_apply _
  right_inv := fun x ↦ by
    apply MonoidAlgebra.ext
    intro d
    change mapBase D e.toRingHom (mapBase D e.symm.toRingHom x) d = _
    rw [at_base,at_base]
    exact e.apply_symm_apply _

variable {O σ : Type u} [CommRing O] [Fintype σ] {p : ℕ} [Fact p.Prime] [Finite D]

def full (e : MvPowerSeries σ O ≃+* weights O σ p) :
    MonoidAlgebra (MvPowerSeries σ O) D ≃+*
      WithFixed (G:=fun i ↦ GroupOf σ (p^i)) O D (drop σ p) :=
  (group_change D e).trans (comparison (G:=fun i ↦ GroupOf σ (p^i)) O D (drop σ p))

theorem full_at (e : MvPowerSeries σ O ≃+* weights O σ p)
    (y : MonoidAlgebra (MvPowerSeries σ O) D) (i : ℕ) (g : GroupOf σ (p^i)) (d : D) :
    (full D e y).1 i (g,d) = proj O σ p i (e (y d)) g := by
  have t := comparison_at (G:=fun i ↦ GroupOf σ (p^i)) O D (drop σ p)
    (group_change D e y) i g d
  have h : group_change D e y d = e (y d) := at_base D e.toRingHom y d
  rw [h] at t
  exact t

end BUFM.InverseBases.Coordinates
end
#print axioms BUFM.InverseBases.Coordinates.full_at



end


-- WeightOrdinary
section


/-! # Ordinary finite freeness and specialization over formal series -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    {R : Representatives A I} {σ : Type u} [Fintype σ] [DecidableEq σ] {X : ℕ → Type u}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {D : Type u} [CommGroup D] [Finite D] [∀ i, MulAction (Diagonal.GroupOf σ (p^i) × D) (X i)]


open InverseBases InverseBases.GroupRing


open InverseBases.Coordinates Diagonal

theorem reduction_onto (i : ℕ) : Function.Surjective (Coordinates.drop σ p i) := by
  intro g
  refine ⟨∏ j, generator (p^(i+1)) j ^ (g j).toAdd.val,?_⟩
  rw [map_prod]
  simp only [map_pow,Coordinates.drop,reduce_basis]
  exact generators g

theorem series_control (L : GoodLabels I O)
    (S : ∀ i, Site R O (GroupOf σ (p^i) × D) (X i))
    (B : ∀ i, Link (S i) (S (i+1)) ((Coordinates.drop σ p i).prodMap (MonoidHom.id D)))
    (hd : IsPGroup p D) :
    ∃ e : MvPowerSeries σ O ≃+* weights O σ p,
      (∀ i, Tests ((Coordinates.proj O σ p i).comp e.toRingHom)) ∧
      Over (R := fun i ↦ MonoidAlgebra O (GroupOf σ (p^i) × D)) (M := fun i ↦ (S i).M L)
        (fixed (G:=fun i ↦ GroupOf σ (p^i)) O D (Coordinates.drop σ p))
        (fun i ↦ (B i).transition L) (Coordinates.full D e) := by
  obtain ⟨e,he⟩ := parameters O σ p
  have h := control (Δ:=fun i ↦ GroupOf σ (p^i) × D) (X:=X) (p:=p) L S
    (fun i ↦ (Coordinates.drop σ p i).prodMap (MonoidHom.id D)) B
    (fun _ ↦ product_primary p Cover.power_diagonal hd)
    (fun i ↦ fixed_surjective (reduction_onto (σ:=σ) (p:=p) i))
  exact ⟨e,he,h.over _⟩

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.series_control


end


-- FixedDepthSubgroups
section



/-! # The two retained characters as a single character of an Iwahori level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
namespace BUFM.Control.Cover.AuxiliarySubgroups
open Diagonal Patch.Coefficients Iwahori.Alcove Adeles Panel CompactPoints Common FixedDepth
universe u
variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}
    {X₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
variable (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)

abbrev beforeQ := B.q.refineAt B.U (iw B.places ι)
def totalQ : B.beforeQ →* Factors ιw (Ω × GroupOf (J × ι) (p^(2*j))) p a where
  toFun u :=
    let d := B.χ ⟨u.val,u.prop.1⟩
    (d.1,d.2,(B.δ ⟨B.q.proj u.val,u.prop.2⟩)⁻¹)
  map_one' := by
    have h : (⟨B.q.proj (1 : B.beforeQ).val,(1 : B.beforeQ).prop.2⟩ :
        iw B.places ι) = 1 := Subtype.ext (map_one _)
    change ((B.χ 1).1,(B.χ 1).2,_) = _
    rw [map_one,h,map_one,inv_one]
    rfl
  map_mul' u v := by
    let x : B.U := ⟨u.val,u.prop.1⟩
    let y : B.U := ⟨v.val,v.prop.1⟩
    let z : iw B.places ι := ⟨B.q.proj u.val,u.prop.2⟩
    let w : iw B.places ι := ⟨B.q.proj v.val,v.prop.2⟩
    have h : (⟨B.q.proj (u*v).val,(u*v).prop.2⟩ : iw B.places ι) = z*w :=
      Subtype.ext (map_mul _ _ _)
    change ((B.χ (x*y)).1,(B.χ (x*y)).2,_) = _
    rw [map_mul,h,map_mul,mul_inv]
    rfl

omit [Fintype J] [DecidableEq J] in
theorem totalQ_kernel : kernelGroup B.totalQ = B.UY := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    change B.totalQ u = 1 at hu
    refine ⟨kernel_mem (χ:=B.χ) ⟨u.val,u.prop.1⟩ ?_,
      kernel_mem (χ:=B.δ) ⟨B.q.proj u.val,u.prop.2⟩ ?_⟩
    · have h₁ := congrArg Prod.fst hu
      have h₂ := congrArg (fun x ↦ x.2.1) hu
      exact Prod.ext h₁ h₂
    have h₃ := congrArg (fun x ↦ x.2.2) hu
    exact inv_eq_one.mp h₃
  rintro x ⟨⟨w,hw,rfl⟩,h⟩
  obtain ⟨z,hz,he⟩ := h
  change z.val = B.q.proj w.val at he
  have hz' : B.q.proj w.val ∈ iw B.places ι := he ▸ z.prop
  let u : B.beforeQ := ⟨w.val,w.prop,hz'⟩
  have e : (⟨B.q.proj u.val,u.prop.2⟩ : iw B.places ι) = z := Subtype.ext he.symm
  refine kernel_mem u ?_
  change ((B.χ w).1,(B.χ w).2,(B.δ ⟨B.q.proj u.val,u.prop.2⟩)⁻¹) = _
  rw [e,show B.χ w = 1 from hw,show B.δ z = 1 from hz,inv_one]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem lift_localQ (z : iw B.places ι) :
    ∃ u : B.U, u.val = B.q.incl z.val ∧ B.χ u = 1 := by
  obtain ⟨u,hu,he⟩ := (B.splitX.member z).1
  exact ⟨u,he,hu⟩

theorem totalQ_onto : Function.Surjective B.totalQ := by
  rintro ⟨g,t,d⟩
  obtain ⟨z,hz⟩ := B.reciprocity.chars.surjective ι d⁻¹
  obtain ⟨v,hv,hv'⟩ := B.lift_localQ z
  obtain ⟨w,hw,hw'⟩ := B.away (g,t)
  have he : B.q.proj (w*v).val = z.val := by
    rw [Subgroup.coe_mul,map_mul,hw',hv,B.q.left,one_mul]
  have hz' : B.q.proj (w*v).val ∈ iw B.places ι := he.symm ▸ z.prop
  let u : B.beforeQ := ⟨(w*v).val,(w*v).prop,hz'⟩
  have eq : (⟨B.q.proj u.val,u.prop.2⟩ : iw B.places ι) = z := Subtype.ext he
  refine ⟨u,?_⟩
  change ((B.χ (w*v)).1,(B.χ (w*v)).2,(B.δ ⟨B.q.proj u.val,u.prop.2⟩)⁻¹) = _
  rw [map_mul,hw,hv',mul_one,eq,show B.δ z = d⁻¹ from hz,inv_inv]

omit [Fintype J] [DecidableEq J] in
theorem Realization.totalQ_action (F : B.Realization) (u : B.beforeQ) (y : M₀) :
    F.QY.π (T₀.translate u.val y) =
      ((B.totalQ u).1,(B.totalQ u).2.1) • (B.totalQ u).2.2 • F.QY.π y := by
  let w : B.U := ⟨u.val,u.prop.1⟩
  let z : iw B.places ι := ⟨B.q.proj u.val,u.prop.2⟩
  obtain ⟨v,hv,hv'⟩ := B.lift_localQ z
  have he : B.q.proj (w*v⁻¹).val = 1 := by
    rw [Subgroup.coe_mul,map_mul,Subgroup.coe_inv,map_inv,hv,B.q.left]
    exact mul_inv_cancel _
  have eq : u.val = (w*v⁻¹).val * B.q.incl z.val := by
    rw [← hv,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]
  change _ = B.χ w • (B.δ z)⁻¹ • F.QY.π y
  rw [eq,T₀.translate_mul,F.lifts.small _ he,map_mul,map_inv,hv',inv_one,mul_one,← B.q.acts]
  have h := F.units z⁻¹ y
  rw [Subgroup.coe_inv,inv_inv,map_inv] at h
  rw [h]

end BUFM.Control.Cover.AuxiliarySubgroups
end

end


-- AnyDepthTwice
section


/-! # Fibre sums through two successive quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable {Ω Z : Type u} [CommGroup Ω] [MulAction Ω Z] {r : Γ →* Ω} {s : Δ →* Ω}
    (hq : Function.Surjective q) (eqn : ∀ d, r (q d) = s d)

namespace Orbit
variable (B : Orbit q X Y) (D : Orbit s Z Y)

section
variable [Fintype q.ker] [Fintype r.ker] [Fintype s.ker]

include eqn in
theorem sum_kernel (f : Δ → O) (a : r.ker → Δ) (ha : ∀ d, q (a d) = d.val) :
    ∑ t : s.ker, f t.val = ∑ d : r.ker, ∑ b : q.ker, f (b.val * a d) := by
  let g : r.ker × q.ker → s.ker := fun x ↦ ⟨x.2.val * a x.1,by
    rw [MonoidHom.mem_ker,← eqn,map_mul,MonoidHom.mem_ker.mp x.2.prop,one_mul,ha]
    exact x.1.prop⟩
  have hg (x : r.ker × q.ker) : q (g x).val = x.1.val := by
    change q (x.2.val * a x.1) = _
    rw [map_mul,MonoidHom.mem_ker.mp x.2.prop,one_mul,ha]
  have hi : Function.Injective g := by
    rintro ⟨u,v⟩ ⟨x,y⟩ h
    have he := (hg (u,v)).symm.trans ((congrArg (fun z : s.ker ↦ q z.val) h).trans (hg _))
    have hux : u = x := Subtype.ext he
    subst x
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel (congrArg Subtype.val h)))
  have hs : Function.Surjective g := by
    intro z
    let d : r.ker := ⟨q z.val,(eqn _).trans z.prop⟩
    let b : q.ker := ⟨z.val * (a d)⁻¹,by
      rw [MonoidHom.mem_ker,map_mul,map_inv,ha]
      exact mul_inv_cancel _⟩
    exact ⟨(d,b),Subtype.ext (inv_mul_cancel_right _ _)⟩
  symm
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.ofBijective g ⟨hi,hs⟩) _ _ fun _ ↦ rfl

omit hq eqn in
theorem sum_over (f : Y → O) (y : Y) :
    B.sum f (B.π y) = ∑ d : q.ker, f (d.val • y) := by
  have h := congrFun (B.norm f) y
  rw [Finset.sum_apply] at h
  exact h

theorem sum_twice (f : Y → O) : D.sum f = (B.divide D hq eqn).sum (B.sum f) := by
  let E := B.divide D hq eqn
  let a : r.ker → Δ := fun d ↦ (hq d.val).choose
  have ha (d : r.ker) : q (a d) = d.val := (hq d.val).choose_spec
  funext z
  let y := D.lift z
  have h₁ : D.π y = z := D.right _
  have h₂ : E.π (B.π y) = z := (B.factor_π eqn D y).trans h₁
  change D.sum f z = E.sum (B.sum f) z
  rw [← h₂,E.sum_over,h₂,← h₁,D.sum_over]
  refine (sum_kernel (q:=q) eqn (fun d ↦ f (d • y)) a ha).trans ?_
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← ha,← B.equiv,B.sum_over]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg f (mul_smul _ _ _)

end
end Orbit

end BUFM.Control.FixedDepth
end

end


-- AnyDepthMap
section


/-! # Lower triangular change on the actual quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable [MulAction Γ Y] {N : Site R O Γ Y} {Ω : Type u} [CommGroup Ω]
    {r : Γ →* Ω} {U : Cut S r} {V : Cut N r}

namespace Cut

/-- A lower triangular change before cutting down the retained group. -/
structure Change (U : Cut S r) (V : Cut N r) where
  onto : Function.Surjective r
  map : Y → X
  compatible : S.P.Compatible N.P map
  equiv : ∀ d : Γ, ∀ y, map (d • y) = d • map y
  depth : Lowering R S.P N.P

namespace Change
variable (D : Change U V)

def reduced : V.X → U.X := U.orbit.π ∘ D.map ∘ V.orbit.lift

theorem square (y : Y) : D.reduced (V.orbit.π y) = U.orbit.π (D.map y) := by
  obtain ⟨t,ht⟩ := V.orbit.fibre (V.orbit.lift (V.orbit.π y)) y (V.orbit.right _)
  change U.orbit.π (D.map _) = _
  conv => rhs; rw [← ht,D.equiv,U.orbit.equiv,MonoidHom.mem_ker.mp t.prop,one_smul]

theorem over : U.site.P.Compatible V.site.P D.reduced := by
  intro a
  rw [← V.compatible,D.square,D.compatible,U.compatible]

theorem respects (a : Ω) (z : V.X) : D.reduced (a • z) = a • D.reduced z := by
  obtain ⟨t,rfl⟩ := D.onto a
  obtain ⟨y,rfl⟩ := (show Function.Surjective V.orbit.π from
    fun x ↦ ⟨V.orbit.lift x,V.orbit.right x⟩) z
  rw [← V.orbit.equiv,D.square,D.equiv,U.orbit.equiv,D.square]

end Change
end Cut

variable [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

theorem Site.values_raise {v : Y → X} (h : S.P.Compatible N.P v)
    (e : ∀ d : Γ, ∀ y, v (d • y) = d • v y) (x : S.M L) :
    N.values L (Site.raise L h e x) = pull O v (S.values L x) := by
  apply (grid N.free).injective
  rw [Site.grid_values]
  change (Site.pull_equivariant (O:=O) e).converted S.free N.free x.val = _
  rw [← S.grid_values L x,on_functions]

namespace Cut.Change
variable [Finite Ω] (D : Change U V)

def lift : U.site.M L →ₗ[MonoidAlgebra O Ω] V.site.M L :=
  Site.raise L D.over D.respects

omit [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem values_lift (x : U.site.M L) :
    V.site.values L (D.lift L x) = pull O D.reduced (U.site.values L x) :=
  Site.values_raise L D.over D.respects x

theorem lift_back (x : U.site.M L) :
    V.back L (D.lift L x) = Site.raise L D.compatible D.equiv (U.back L x) := by
  apply N.values_injective L
  rw [V.values_back,D.values_lift,Site.values_raise,U.values_back]
  exact funext fun y ↦ congrArg (U.site.values L x) (D.square y)

end Cut.Change

end BUFM.Control.FixedDepth
end

end


-- AnyDepthLower
section


/-! # Lower-depth pullback after cutting is an isomorphism on ordinary parts -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable [MulAction Γ Y] {N : Site R O Γ Y} {Ω : Type u} [CommGroup Ω]
    {r : Γ →* Ω} {U : Cut S r} {V : Cut N r}

namespace Cut

namespace Change
variable [Finite Γ] [Finite Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O) (D : Change U V)
attribute [local instance] Cut.finKer

theorem lift_bijective : Function.Bijective (D.lift L) := by
  have h := Site.raise_bijective L D.compatible D.equiv D.depth
  constructor
  · intro x y hxy
    apply U.injective L
    apply h.1
    rw [← D.lift_back,← D.lift_back,hxy]
  intro y
  obtain ⟨x,hx⟩ := h.2 (V.back L y)
  have hk : ∀ d : r.ker, of O Γ d.val • x = x := by
    intro d
    apply h.1
    rw [map_smul,hx]
    exact (V.back_range L _).mp ⟨y,rfl⟩ d
  obtain ⟨z,rfl⟩ := (U.back_range L x).mpr hk
  exact ⟨z,V.injective L ((D.lift_back L z).trans hx)⟩

def lower : V.site.M L ≃ₗ[MonoidAlgebra O Ω] U.site.M L :=
  (LinearEquiv.ofBijective (D.lift L) (D.lift_bijective L)).symm

theorem lift_sum (x : S.M L) :
    D.lift L (U.sum L x) = V.sum L (Site.raise L D.compatible D.equiv x) := by
  apply V.injective L
  rw [D.lift_back,U.back_sum,V.back_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

theorem lower_sum (y : N.M L) :
    D.lower L (V.sum L y) = U.sum L (Site.lower L D.compatible D.equiv D.depth y) := by
  obtain ⟨x,rfl⟩ := (Site.raise_bijective L D.compatible D.equiv D.depth).2 y
  rw [← D.lift_sum]
  change D.lower L ((D.lower L).symm (U.sum L x)) =
    U.sum L (Site.lower L D.compatible D.equiv D.depth
      ((Site.lower L D.compatible D.equiv D.depth).symm x))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Change
end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyDepthComparison
section


/-! # Specialization commutes with the actual lower-depth pullback -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable {Ω : Type u} [CommGroup Ω] {r : Γ →* Ω} {s : Δ →* Ω}
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (eqn : ∀ d, r (q d) = s d)
    (U : Cut S r) (V : Cut T s) (B : Link S T q)

namespace Cut
attribute [local instance] Cut.finKer

def comparison : Change U (V.middle hq eqn B) :=
  ⟨hr,B.map,B.over,B.equiv,B.depth⟩

variable [Finite Δ] [Finite Γ] [Finite Ω]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

omit [Fintype X] [DecidableEq X] [Finite Ω] [Finite Δ] [Finite Γ] [Fintype Y]
  [DecidableEq Y] [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] in
theorem compare_map (a : A) :
    (comparison hq hr eqn U V B).reduced (V.site.P.π a) = U.site.P.π a :=
  (comparison hq hr eqn U V B).over a

omit [Finite Ω] [Fintype X] [DecidableEq X] in
theorem drop_values (x : T.M L) :
    B.middle.values L (B.drop L x) = B.orbit.sum (T.values L x) := by
  apply (grid B.middle.free).injective
  rw [Site.grid_values]
  change regular B.middle.free T.free B.orbit.along x.val = _
  rw [← T.grid_values L x,on_grid_sum]

omit [Fintype X] [DecidableEq X] in
theorem sum_twice (x : T.M L) :
    V.sum L x = (V.middle hq eqn B).sum L (B.drop L x) := by
  apply V.site.values_injective L
  rw [V.values_sum]
  refine (B.orbit.sum_twice hq eqn V.orbit (T.values L x)).trans ?_
  exact (congrArg (V.middle hq eqn B).orbit.sum (drop_values B L x).symm).trans
    ((V.middle hq eqn B).values_sum L _).symm

/-- Read a common quotient using either stage. The vertical comparison
is inverse pullback along the actual map of coset spaces. -/
def compare : V.site.M L ≃ₗ[MonoidAlgebra O Ω] U.site.M L :=
  (comparison hq hr eqn U V B).lower L

theorem compare_sum (x : T.M L) :
    compare hq hr eqn U V B L (V.sum L x) = U.sum L (B.transition L x) := by
  rw [V.sum_twice hq eqn B L x]
  exact (comparison hq hr eqn U V B).lower_sum L _

omit [Finite Δ] [Fintype Y] [DecidableEq Y] in
theorem compare_pull (x : U.site.M L) (a : A) :
    V.site.values L ((compare hq hr eqn U V B L).symm x) (V.site.P.π a) =
      U.site.values L x (U.site.P.π a) := by
  let D := comparison hq hr eqn U V B
  have h := congrFun (D.values_lift L x) (V.site.P.π a)
  exact h.trans (congrArg (U.site.values L x) (D.over a))

end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyDepthWindow
section


/-! # Independence of the lower triangular depth on a fixed finite quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {A I O Ω : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [CommGroup Ω] [Finite Ω]
    {R : Representatives A I} {G Y : ℕ → Type u} [∀ i, CommGroup (G i)]
    [∀ i, Finite (G i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, MulAction (G i) (Y i)] {S : ∀ i, Site R O (G i) (Y i)}
    (q : ∀ i, G (i+1) →* G i) (B : ∀ i, Link (S i) (S (i+1)) (q i))
    (L : GoodLabels I O) {n : ℕ}
    (r : ∀ i, n ≤ i → G i →* Ω) (C : ∀ i h, Cut (S i) (r i h))
    (hq : ∀ i, Function.Surjective (q i)) (hr : ∀ i h, Function.Surjective (r i h))
    (eqn : ∀ i h d, r i h (q i d) = r (i+1) (Nat.le_succ_of_le h) d)

/-- Both the quotient of adelic points and the actual ordinary functions
are compared along the given links. The last assertion holds on every
coherent sequence, before any choice of basis or scalar presentation. -/
theorem Cut.window {i j : ℕ} (hi : n ≤ i) (hij : i ≤ j)
    (hq : ∀ k, Function.Surjective (q k)) (hr : ∀ k h, Function.Surjective (r k h))
    (eqn : ∀ k h d, r k h (q k d) = r (k+1) (Nat.le_succ_of_le h) d) :
    let U := C i hi
    let V := C j (hi.trans hij)
    ∃ (m : V.X → U.X) (e : V.site.M L ≃ₗ[MonoidAlgebra O Ω] U.site.M L),
      U.site.P.Compatible V.site.P m ∧
      (∀ g : Ω, ∀ y, m (g • y) = g • m y) ∧
      (∀ x, V.site.values L (e.symm x) = pull O m (U.site.values L x)) ∧
      (∀ x : ∀ a, (S a).M L, (∀ a, (B a).transition L (x (a+1)) = x a) →
        e (V.sum L (x j)) = U.sum L (x i)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨id,LinearEquiv.refl _ _,fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,
      fun _ _ ↦ rfl⟩
  | succ j h ih =>
    obtain ⟨m,e,hm,he,hv,hx⟩ := ih
    let u := hi.trans h
    let v := Nat.le_succ_of_le u
    let D := Cut.comparison (hq j) (hr j u) (eqn j u) (C j u) (C (j+1) v) (B j)
    let E := Cut.compare (hq j) (hr j u) (eqn j u) (C j u) (C (j+1) v) (B j) L
    refine ⟨m ∘ D.reduced,E.trans e,hm.trans D.over,?_,?_,?_⟩
    · intro g y
      rw [Function.comp_apply,Function.comp_apply,D.respects,he]
    · intro x
      exact (D.values_lift L (e.symm x)).trans (congrArg (pull O D.reduced) (hv x))
    intro x hco
    have he' : E ((C (j+1) v).sum L (x (j+1))) = (C j u).sum L (x j) :=
      (Cut.compare_sum (hq j) (hr j u) (eqn j u) _ _ (B j) L _).trans
        (congrArg ((C j u).sum L) (hco j))
    exact (congrArg e he').trans (hx x hco)

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Cut.window

end


-- FixedDepthBoth
section




/-! # The free diagonal action with both old and auxiliary factors retained -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 360000
noncomputable section
namespace BUFM.Control.FixedDepth
open Adeles
universe u
variable {Γ Ω Δ X Y A I : Type u} [CommGroup Γ] [CommGroup Ω] [CommGroup Δ]
    [MulAction (Γ × Ω) X] [MulAction (Γ × Ω) Y] [MulAction Δ Y]
    {P : Level A Y} {R : Representatives A I}
    (Q : Cover (Γ × Ω) Δ X Y)

def both (Q : Cover (Γ × Ω) Δ X Y) : MulAction (Γ × Ω × Δ) Y where
  smul d y := (d.1,d.2.1) • d.2.2 • y
  one_smul y := by
    change (1 : Γ × Ω) • (1 : Δ) • y = y
    rw [one_smul,one_smul]
  mul_smul := by
    rintro ⟨g,t,d⟩ ⟨h,u,e⟩ y
    change ((g,t)*(h,u)) • (d*e) • y = (g,t) • d • (h,u) • e • y
    rw [mul_smul,mul_smul,Q.commute (h,u) d]

theorem both_free (h : Free (Γ × Ω) X) :
    letI := both Q
    Free (Γ × Ω × Δ) Y := by
  letI := both Q
  rintro y ⟨g,t,d⟩ ⟨g',t',d'⟩ he
  change (g,t) • d • y = (g',t') • d' • y at he
  have hx := congrArg Q.π he
  rw [Q.equivariant,Q.equivariant,Q.invariant,Q.invariant] at hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h (Q.π y) hx)
  have hd := Q.free y (MulAction.injective (g,t) he)
  rw [hd]

theorem both_one {T : Translates A} {g : Γ} {t : Ω} {d : Δ}
    (h : T.Normalized P (g,t)) (k : T.Normalized P d) :
    letI := both Q
    T.Normalized P (g,t,d) := by
  letI := both Q
  intro a
  obtain ⟨b,hb,e,he⟩ := k a
  obtain ⟨z,hz,f,hf⟩ := h b
  refine ⟨z,hz.trans (congrArg ((g,t) • ·) hb), f.trans e,?_⟩
  intro i
  exact (hf i).trans (congrArg ((g,t) • ·) (he (f i)))

theorem both_normal (h : R.Normalized P (Γ × Ω)) (k : R.Normalized P Δ) :
    letI := both Q
    R.Normalized P (Γ × Ω × Δ) := by
  letI := both Q
  exact ⟨fun d ↦ both_one Q (h.positive (d.1,d.2.1)) (k.positive d.2.2),
    fun d i j ↦ both_one Q (h.good (d.1,d.2.1) i j) (k.good d.2.2 i j)⟩

end BUFM.Control.FixedDepth
end

end


-- FixedDepthPanel
section


/-! # Freeness and the two sets of normalized operators on the actual auxiliary cosets -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
namespace BUFM.Control.Cover.AuxiliarySubgroups
open Diagonal Patch.Coefficients Iwahori.Alcove Adeles Panel CompactPoints Common FixedDepth
universe u
variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}
    {X₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
variable {B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω}
variable (F : B.Realization) (reps : Lists (allFactors C₀.N) C₀.s R₀.positive)

def Realization.allAction :
    MulAction (Factors ιw (Ω × GroupOf (J × ι) (p^(2*j))) p a) F.Y :=
  FixedDepth.both (Γ:=GroupOf ιw (p^a)) (Ω:=Ω) (F.levels.panel reps).cover

omit [Fintype J] [DecidableEq J] in
include reps in
theorem Realization.freedom (hp : IsPGroup p Ω) : Free (Factors ιw Ω p a) F.X := by
  let Q := (F.levels.panel reps).level
  obtain ⟨D,_⟩ := F.levels.deck.cover (factors_pgroup hp)
  have h : Free (Factors ιw Ω p a) F.L := D.free
  have trans (g : Factors ιw Ω p a) (x : F.X) : Q.forget (g • x) = g • Q.forget x := by
    obtain ⟨v,hv,hw,_⟩ := Q.transport g
    obtain ⟨w,rfl⟩ := Q.full x
    rw [← hv,Q.compat,Q.compat,hw]
  intro x a b he
  apply h (Q.forget x)
  exact (trans a x).symm.trans ((congrArg Q.forget he).trans (trans b x))

theorem Realization.normalized :
    letI := F.allAction reps
    R₀.Normalized F.QY (Factors ιw (Ω × GroupOf (J × ι) (p^(2*j))) p a) := by
  let P := F.levels.panel reps
  have h := F.ordinaryY.factored.level.diamonds reps F.ordinaryY.separate F.levels.diamonds
  exact FixedDepth.both_normal P.cover h (P.auxiliary.sep.normalized P.auxiliary.operators)

theorem Realization.site {K E : Type u} [Field K] [Algebra O K]
    {J' : E → Type u} {α : I → E → ℕ → K} {Z : ∀ i, (F.Y → O) →ₗ[O] (J' i → K)}
    (hp : IsPGroup p Ω) (hc : R₀.Disjoint)
    (hd : ∀ x, (∀ i, Z i x = 0) → x = 0)
    (ht : ∀ i j k x, Z j ((R₀.good i k).op F.QY x) = α i j k • Z j x) :
    letI := F.allAction reps
    ∃ S : Site R₀ O (Factors ιw (Ω × GroupOf (J × ι) (p^(2*j))) p a) F.Y,
      S.P = F.QY := by
  letI := F.allAction reps
  obtain ⟨H,hH,_⟩ := (F.ordinaryY.factored.level.effective reps).operators hc hd ht
  exact ⟨⟨F.QY,H,hH,F.normalized reps,
    FixedDepth.both_free (F.levels.panel reps).cover (F.freedom reps hp)⟩,rfl⟩

end BUFM.Control.Cover.AuxiliarySubgroups
end
#print axioms BUFM.Control.Cover.AuxiliarySubgroups.Realization.site

end
