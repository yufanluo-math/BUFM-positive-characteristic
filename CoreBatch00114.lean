import CoreBatch00111
import Positive.TransportTests
import Positive.MatchedImage
import Positive.MatrixRule
import Positive.TangentBase
import BUFM.TangentTuple
import BUFM.JetTransport
import Positive.TangentCardinal


-- Positive.StableFibre
section



/-! # Stability of the saturated lattice and its finite specializations -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open Lattice
variable {Δ : Type u} [Group Δ] (q : G →* Δ) (ht : ∀ g : q.ker, (r g.val).tag = 1)
    {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K] [IsDomain B]
    {S : Type u} [CommRing S] [IsNoetherianRing S] {μ : Z →* Sˣ}
    {f : B →+* S} (sf : Function.Surjective f) (hf : ∀ z, f (ν z).val = (μ z).val)

abbrev imageAlgebra (K : Type u) [Field K] [Algebra B K] :=
  hull (change (representation r q ht) (algebraMap B K))

omit [IsDomain B] [IsFractionRing B K] in
theorem stable_integral (g : G) (X : Mat ι B)
    (hx : X ∈ moduleOf (imageAlgebra q ht K)) :
    adj d ν (r g) X ∈ moduleOf (imageAlgebra q ht K) := by
  let j := algebraMap B K
  let h := fun z ↦ (rfl : j (ν z).val = ((Polar.induced j ν) z).val)
  let t := (Point.map d (ν := ν) (μ := Polar.induced j ν) j h).comp r
  have ht' (x : q.ker) : (t x.val).tag = 1 := ht x
  rw [moduleOf,mem_integral,change_adj (μ := Polar.induced j ν) j h]
  exact stable_hull (r := t) q ht' g _ hx

omit [IsDomain B] [IsFractionRing B K] in
include hf in
theorem stable_fibre :
    Stable ((Point.map d f hf).comp r) (quotientAlgebra (imageAlgebra q ht K) sf) := by
  intro g X hx
  obtain ⟨Y,hy,he⟩ := lift_elem (imageAlgebra q ht K) sf ⟨X,hx⟩
  change f.mapMatrix Y = X at he
  rw [← he,MonoidHom.comp_apply,← change_adj]
  exact reduce_mem _ sf (stable_integral q ht g _ hy)

omit [IsDomain B] [IsNoetherianRing S] in
theorem inside_fibre (X) (hx : X ∈ quotientAlgebra (imageAlgebra q ht K) sf) :
    Pattern.On M X := by
  obtain ⟨Y,hy,he⟩ := lift_elem (imageAlgebra q ht K) sf ⟨X,hx⟩
  let j := algebraMap B K
  let h := fun z ↦ (rfl : j (ν z).val = ((Polar.induced j ν) z).val)
  let t := (Point.map d (ν := ν) (μ := Polar.induced j ν) j h).comp r
  have ht' (x : q.ker) : (t x.val).tag = 1 := ht x
  have ha : Pattern.On M (j.mapMatrix Y) := hull_inside (r := t) q ht' _ hy
  intro i k hne
  have hz : j (Y i k) = 0 := ha i k hne
  change f.mapMatrix Y = X at he
  rw [← he]
  change f (Y i k) = 0
  rw [IsFractionRing.injective B K (hz.trans (map_zero _).symm),map_zero]

end BUFM.SubDual

end
end


-- Positive.KernelLog
section



/-! # Using the frozen basis on the joint kernel -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

open SubDual
variable [IsNoetherianRing S] [IsNoetherianRing R] {r : G →* Point d ν}
    {Δ : Type u} [Group Δ] {q : G →* Δ} {tag : ∀ g : q.ker, (r g.val).tag = 1}
    {K F : Type u} [Field K] [Field F] [Algebra S K] [Algebra R F]

abbrev curveHull (F : Type u) [Field F] [Algebra R F] (s : S →+* R) (q : G →* Δ)
    (tag : ∀ g : q.ker, (r g.val).tag = 1) :=
  imageAlgebra (r := (specialize d s ν).comp r) q (fun h ↦ tag h) F

def Frozen (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))
    (D : S →+ R) : Prop :=
  ∀ i, (r (I.marks i).val).mat.val.map D = 0

theorem on_kernel (I : Lattice.Tests (imageAlgebra q tag K) (representation r q tag))
    (D : Differential l s) (hz : Frozen I D.d) (hn : algebraMap R F (s I.a) ≠ 0)
    (h : q.ker) : logAt s D.d (r h.val).mat ∈ Lattice.moduleOf (curveHull F s q tag) := by
  let j := algebraMap R F
  let t := j.comp s
  let y := representation r q tag
  have hv (i) : (y (I.marks i)).map (reduceDiff D j).d = 0 := by
    change ((r (I.marks i).val).mat.val.map D.d).map j = 0
    rw [hz i,Matrix.map_zero _ (map_zero _)]
  have hx := I.derivative (f := t) hn (rule (reduceDiff D j)) hv
    (Lattice.hull_mem y (algebraMap S K)) h
  change j.mapMatrix (logAt s D.d (r h.val).mat) ∈ Lattice.hull (Lattice.change y t)
  rw [logAt_map,logAt,← repr_inv r q tag h]
  exact mul_mem hx (Lattice.gen_mem (Lattice.change y t) h⁻¹)

end BUFM.SectionNine

end
end


-- Positive.StableTransport
section



/-! # The coefficient action after changing the presentation -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open Lattice
variable {Y : Type u} [Group Y] {t : Y →* Point d ν}

theorem Stable.of_range (w : Stable r U) (h : t.range ≤ r.range) : Stable t U := by
  intro y X hx
  obtain ⟨g,hg⟩ := h (show t y ∈ t.range from ⟨y,rfl⟩)
  rw [← hg]
  exact w g X hx

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {μ : Z →* Sˣ}
    (f : B →+* S) (hf : ∀ z, f (ν z).val = (μ z).val)
    {Δ Δ' : Type u} [Group Δ] [Group Δ'] (q : G →* Δ)
    (ht : ∀ g : q.ker, (r g.val).tag = 1)
    (q' : Y →* Δ') (s : Y →* Point d μ) (hs : ∀ g : q'.ker, (s g.val).tag = 1)

theorem image_transport
    (e : q.ker.map ((Point.map d f hf).comp r) = q'.ker.map s) :
    Set.range (f.mapMatrix ∘ representation r q ht) = Set.range (representation s q' hs) :=
  image_transfer e (fun x ↦ x.mat.val)

end BUFM.SubDual

end
end


-- Positive.FlagCompare
section


/-! # Comparison for flags in moving integral frames -/
noncomputable section
namespace BUFM.Lattice
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {ι : Type w} [Fintype ι] [DecidableEq ι]

open GeneralBUFM
variable {K k : Type*} [Field K] [Field k] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    {A B : Submodule K (Matrix ι ι K)} {f : R →+* k}

omit [IsDomain R] in
theorem framed (hf : Function.Surjective f) (U V : Matrix ι ι R) (Q : ι → ι → Prop) :
    specialize f (twisted ((algebraMap R K).mapMatrix U) ((algebraMap R K).mapMatrix V)
      (positions K Q)) ≤ twisted (f.mapMatrix U) (f.mapMatrix V) (positions k Q) := by
  intro X h
  obtain ⟨Y,rfl',rfl⟩ := lifts hf h
  rw [mem_integral,mem_twisted,← map_mul,← map_mul] at rfl'
  rw [mem_twisted,← map_mul,← map_mul]
  intro i j hij
  have hh : algebraMap R K ((V * Y * U) i j) = 0 := rfl' i j hij
  show f ((V * Y * U) i j) = 0
  rw [IsFractionRing.injective R K (hh.trans (map_zero _).symm),map_zero]

variable [IsPrincipalIdealRing R] {P Q : Matrix ι ι R} {σ : Equiv.Perm ι}
theorem compare_net (A B : Submodule K (Matrix ι ι K))
    {F : Submodule k (Matrix ι ι k)} (hF : specialize f B ≤ F)
    (h : Function.Involutive σ) (hP : f.mapMatrix P = Pattern.perm σ)
    (hQ : f.mapMatrix Q = Pattern.perm σ) :
    net (realNorm ((algebraMap R K).mapMatrix P) ((algebraMap R K).mapMatrix Q)) A B ≤
      net (skew k σ) (specialize f A) F := by
  have hx := (bound_inf f A B).trans (Submodule.finrank_mono (inf_le_inf le_rfl hF))
  have hy := real_bound P Q σ h hP hQ A
  unfold net
  exact sub_le_sub (Int.ofNat_le.mpr hx) (Int.ofNat_le.mpr hy)

theorem framed_net (hf : Function.Surjective f) (U V : Matrix ι ι R) (L : ι → ι → Prop)
    (A : Submodule K (Matrix ι ι K))
    (h : Function.Involutive σ) (hP : f.mapMatrix P = Pattern.perm σ)
    (hQ : f.mapMatrix Q = Pattern.perm σ) :
    net (realNorm ((algebraMap R K).mapMatrix P) ((algebraMap R K).mapMatrix Q)) A
      (twisted ((algebraMap R K).mapMatrix U) ((algebraMap R K).mapMatrix V) (positions K L)) ≤
    net (skew k σ) (specialize f A)
      (twisted (f.mapMatrix U) (f.mapMatrix V) (positions k L)) :=
  compare_net A _ (framed hf U V L) h hP hQ

end BUFM.Lattice

end
end


-- Positive.InsideFlag
section



/-! # The local logarithmic derivative preserves the transported flag -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable {F : Type u} [Field F] {u : S →+* F} {D : S →+ F} {U : (Mat ι S)ˣ}

def flag (u : S →+* F) (U : (Mat ι S)ˣ) (Q : ι → ι → Prop) :=
  GeneralBUFM.twisted (u.mapMatrix U.val) (u.mapMatrix U.inv) (GeneralBUFM.positions F Q)

theorem in_flag {Q : ι → ι → Prop} (hq : Transitive Q) (hd : Lattice.Rule u D)
    (hu : U.val.map D = 0) (X : (Mat ι S)ˣ)
    (hx : Pattern.On Q (U.inv * X.val * U.val))
    (hy : Pattern.On Q (U.inv * X.inv * U.val)) :
    logAt u D X ∈ flag u U Q := by
  have hm : (U.inv * X.val * U.val).map D ∈ GeneralBUFM.positions F Q := by
    intro i j hij
    rw [Matrix.map_apply,hx i j hij,map_zero]
  have hn : u.mapMatrix (U.inv * X.inv * U.val) ∈ GeneralBUFM.positions F Q := by
    intro i j hij
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,hy i j hij,map_zero]
  have he := GeneralBUFM.positions_mul hq hm hn
  rw [in_fixed_frame hd hu,map_mul,map_mul] at he
  rw [flag,GeneralBUFM.mem_twisted,logAt]
  have h : u.mapMatrix U.val * u.mapMatrix U.inv = 1 := by
    rw [← map_mul,U.val_inv,map_one]
  simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (u.mapMatrix U.val) (u.mapMatrix U.inv),
    h,one_mul] using he

end BUFM.SectionNine

end
end


-- Positive.CutDirections
section



/-! # Dimension cost for dependent families of matrix conditions -/
noncomputable section
namespace BUFM.SectionNine
open Module IsLocalRing
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {F ι σ T : Type u} [Field F] [Fintype ι] [Fintype σ] [Fintype T]
    {V : Submodule F (σ → F)}

theorem cut {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (f : V →ₗ[F] E) :
    ∃ W : Submodule F (σ → F), W ≤ V ∧ finrank F V ≤ finrank F E + finrank F W ∧
      ∀ x : V, x.val ∈ W → f x = 0 := by
  refine ⟨(LinearMap.ker f).map V.subtype,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [Submodule.finrank_map_subtype_eq,← f.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (Submodule.finrank_le _) _
  · rintro x ⟨y,hy,e⟩
    exact (V.subtype_injective e) ▸ (LinearMap.mem_ker.mp hy)

theorem cut_family (V : Submodule F (σ → F)) (m : T → ℕ)
    (U : T → Submodule F (Mat ι F))
    (f : ∀ i, Fin (m i) → ((σ → F) →ₗ[F] Mat ι F))
    (h : ∀ i a x, x ∈ V → f i a x ∈ U i) :
    ∃ W : Submodule F (σ → F), W ≤ V ∧
      finrank F V ≤ (∑ i, m i * finrank F (U i)) + finrank F W ∧
      ∀ x ∈ W, ∀ i a, f i a x = 0 := by
  let g : V →ₗ[F] (∀ i, Fin (m i) → U i) := LinearMap.pi fun i ↦
    LinearMap.pi (fun a ↦ LinearMap.codRestrict (U i) ((f i a).domRestrict V)
      fun x ↦ h i a x.val x.property)
  obtain ⟨W,hw,hd,hk⟩ := cut g
  refine ⟨W,hw,?_,?_⟩
  · simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] using hd
  intro x hx i a
  exact congrArg Subtype.val (congrFun (congrFun (hk ⟨x,hw hx⟩ hx) i) a)

end BUFM.SectionNine

end
end


-- Positive.FreezeMatrix
section


/-! # Freezing a finite list of matrix values at a prime -/
noncomputable section
namespace BUFM.SectionNine
open Module IsLocalRing Conormal Series MvPowerSeries
universe u v w
set_option maxHeartbeats 1200000

variable {σ Λ F : Type u} [CommRing Λ] [Fintype σ] [Field F]
    {P : Ideal (MvPowerSeries σ Λ)} {t : MvPowerSeries σ Λ →+* F} {b : Finset P}

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
    {π : MvPowerSeries σ Λ →+* S} {rel : Finset (RingHom.ker π)}
namespace Chart
variable (C : Chart π rel) {s : S →+* R} {v : σ → R}

variable {ι : Type u} {j : R →+* F} {X : Matrix ι ι S}

variable [Fintype ι] {τ : Type u} [Fintype τ]
theorem freeze (t : S →+* F) (Y : τ → Matrix ι ι S) :
    ∃ V : Submodule F (σ → F),
      (∀ x ∈ V, admissible t rel x) ∧
      (∀ x ∈ V, ∀ i, C.variation t (Y i) x = 0) ∧
      finrank F (tangent (t.comp π) rel) ≤
        Fintype.card τ * Fintype.card ι ^ 2 + finrank F V := by
  let T := tangent (t.comp π) rel
  let h : T →ₗ[F] (τ → Matrix ι ι F) :=
    LinearMap.pi fun i ↦ (C.variation t (Y i)).domRestrict T
  obtain ⟨V,hV,hL,hE⟩ := cut h
  refine ⟨V,fun _ hx ↦ hV hx,?_,?_⟩
  · intro x hx i
    exact congrFun (hE ⟨x,hV hx⟩ hx) i
  · simpa only [finrank_pi_fintype,finrank_matrix,finrank_self,mul_one,Finset.sum_const,
      Finset.card_univ,smul_eq_mul,sq] using hL

end Chart
end BUFM.SectionNine

end
end


-- Positive.WeightedGap
section


/-! # Grouped local degrees and the strict dimension inequality -/
noncomputable section
namespace BUFM.Lattice
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open GeneralBUFM GeneralBUFM.Node
variable {ι ω κ T : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ω] [DecidableEq ω] [DecidableEq κ] {k : Type*} [Field k]
    {β : ι → κ} {full : Bool} [Fintype T]

def weight {α : Type*} [DecidableEq α] (tag : T → α) (d : T → ℕ) (a : α) : ℤ :=
  ∑ t ∈ Finset.univ.filter (fun t ↦ tag t = a), (d t : ℤ)

theorem regroup {α : Type*} [DecidableEq α] [Fintype α] (tag : T → α) (d : T → ℕ)
    (f : α → ℤ) :
    ∑ t, (d t : ℤ) * f (tag t) = ∑ i, weight tag d i * f i := by
  rw [← Finset.sum_fiberwise Finset.univ tag]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t ht ↦ ?_)
  rw [(Finset.mem_filter.mp ht).2]

def atFlag (p : Order ι) (β : ι → κ) (full : Bool) (k : Type*) [Field k] :
    Option (Tag ι ω) → Submodule k (Mat k (Node ι ω))
  | none => p.rare k
  | some i => p.flag k β full i

theorem regroup_flags (p : Order ι) (β : ι → κ) (full : Bool)
    (tag : T → Option (Tag ι ω)) (d : T → ℕ) (B : Submodule k (Mat k (Node ι ω))) :
    (∑ t, (d t : ℤ) * net (skew k swap) B (atFlag p β full k (tag t))) =
      p.total β full (fun i ↦ weight tag d (some i)) (weight tag d none) B := by
  rw [regroup tag d (fun i ↦ net (skew k swap) B (atFlag p β full k i)),
    Fintype.sum_option,Order.total,add_comm]
  rfl

variable {R K : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {f : R →+* k}
    [Subsingleton ω]
abbrev swapPerm (ι ω : Type*) : Equiv.Perm (Node ι ω) :=
  ⟨swap, swap, swap_swap, swap_swap⟩

theorem weighted (hf : Function.Surjective f)
    (p : Order ι) (ht : Thick β) (tag : T → Option (Tag ι ω)) (d : T → ℕ)
    (hw : ∀ i, weight tag d none * ((Fintype.card (Node ι ω) : ℤ)^2 + 1) ≤ weight tag d (some i))
    {A : Submodule K (Mat K (Node ι ω))} (ha : A < ambient K β full) (hm : Products A)
    {P Q : Matrix (Node ι ω) (Node ι ω) R}
    (hP : f.mapMatrix P = Pattern.perm (swapPerm ι ω))
    (hQ : f.mapMatrix Q = Pattern.perm (swapPerm ι ω))
    (B : T → Submodule K (Mat K (Node ι ω)))
    (hB : ∀ t, specialize f (B t) ≤ atFlag p β full k (tag t)) :
    (∑ t, (d t : ℤ) * net (realNorm ((algebraMap R K).mapMatrix P)
        ((algebraMap R K).mapMatrix Q)) A (B t)) + weight tag d none ≤
      ∑ t, (d t : ℤ) * net (skew k swap) (ambient k β full) (atFlag p β full k (tag t)) := by
  have hr : 0 ≤ weight tag d none := Finset.sum_nonneg fun _ _ ↦ Int.ofNat_nonneg _
  have he := strict_gap hf p ht _ _ hr hw ha hm
  rw [← regroup_flags,← regroup_flags] at he
  refine le_trans (add_le_add ?_ (le_refl (weight tag d none))) he
  refine Finset.sum_le_sum (fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (Int.ofNat_nonneg _))
  exact compare_net (σ := swapPerm ι ω) A _ (hB t) swap_swap hP hQ

end BUFM.Lattice

end
end


-- Positive.SmallVariation
section



/-! # Restricting the variation cocycle without changing its polynomial entries -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) 

open BUFM.Polar (VariationData)
variable {a : T} (w : Stable r U)

abbrev Small (U : Subalgebra B (Mat ι B)) (s : Markers Ω) (r : G →* Point d ν)
    (f : J → B[X]) (a : T) :=
  {x : VariationData s r f a // (∀ g, (x.z.val g).val ∈ U) ∧ ∀ i, x.frame i = 0}

namespace Small
variable (x : Small U s r f a)
def vec (x : Small U s r f a) (g : G) : U :=
  ⟨(x.val.z.val g).val,x.property.1 g⟩

omit [IsTopologicalGroup G] [IsLocalRing B] [Fintype T] [Fintype J] [Fintype W] in
theorem cycle : Z₁ w.action (vec x) := by
  apply Z₁.of_rule
  · apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro g
    have h := IsLocallyConstant.iff_isOpen_fiber_apply.mp x.val.z.property.1 g
    have he : vec x ⁻¹' {vec x g} = x.val.z.val ⁻¹' {x.val.z.val g} := by
      ext k
      exact ⟨fun e ↦ Subtype.ext (congrArg (fun y : U ↦ y.val) (show vec x k = vec x g from e)),
        fun e ↦ Subtype.ext (congrArg (fun y : Polar.Space M B ↦ y.val) (show x.val.z.val k = x.val.z.val g from e))⟩
    rw [he]; exact h
  intro g k
  exact Subtype.ext (congrArg (fun y : Polar.Space M B ↦ y.val) (Z₁.rule x.val.z.property g k))

omit [IsTopologicalGroup G] [IsLocalRing B] [Fintype T] [Fintype J] [Fintype W] in
theorem zero_at_old (i : T) (g : Ω.D (old i)) : vec x (Ω.i (old i) g) = 0 := by
  apply Subtype.ext
  change (x.val.z.val _).val = 0
  rw [x.val.at_old,x.property.2,map_zero,sub_zero]; rfl

def data : ∀ v, (atSlot w.action (locals H) v).E :=
  Sum.rec (fun _ ↦ (0 : U)) (Sum.rec
    (fun j ↦ (⟨(vec x ∘ Ω.i (aux j),x.val.k j),Z₁.restrict (cycle w x) Ω (aux j),
      x.val.degree j,x.val.at_mark j⟩ : markParams w.action (locals H) j))
    (fun i ↦ (⟨_,Z₁.restrict (cycle w x) Ω (infinity i)⟩ :
      cocycles (w.action.comp (Ω.i (infinity i))))))

def pack : Tangent w.action (locals H) a :=
  ⟨⟨(vec x,data H w x),cycle w x,by
    rintro (i|j|i)
    · apply _root_.funext
      intro g
      change w.action (Ω.i (old i) g) 0 - 0 = vec x (Ω.i (old i) g)
      rw [zero_at_old,map_zero,sub_zero]
    · rfl
    · rfl⟩,rfl⟩
end Small
end BUFM.SubDual

end
end


-- Positive.SmallInjection
section


/-! # Recovering the variation data from the restricted parameter tuple -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (Point Symmetry representation twisted scalar ordinaryMatrix)
open BUFM.Polar.Point (adj)
variable {ι G Z B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] {M : ι → ι → Prop}
    {d : Symmetry M Z} {ν : Z →* Bˣ} {P : Projector ι B} {U : Subalgebra B (Mat ι B)}
    {r : G →* Point d ν}

open BUFM.Polar (old aux infinity Markers AtPoint)
variable [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {f : J → B[X]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω} {α : B}
    (H : AtPoint s r f ε tr) 

open BUFM.Polar (VariationData)
variable {a : T} (w : Stable r U)

namespace Small

def polynomial (y : Tangent w.action (locals H) a) (j : J) :=
  (show markParams w.action (locals H) j from y.val.val.2 (aux j)).val.2

omit [IsTopologicalGroup G] in
theorem injective : Function.Injective (pack (a := a) H w) := by
  intro x y h
  apply Subtype.ext
  apply VariationData.ext
  · apply Subtype.ext
    apply _root_.funext
    intro g
    apply Subtype.ext
    exact congrArg (fun z : Tangent w.action (locals H) a ↦ (z.val.val.1 g).val) h
  · exact _root_.funext fun i ↦ (x.property.2 i).trans (y.property.2 i).symm
  · exact congrArg (polynomial H w) h

end Small
end BUFM.SubDual

end
end


-- Positive.NarrowWords
section



/-! # Transport of the support and zero-frame conditions between presentations -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet Polynomial
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G T J W B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [Finite B] [IsNoetherianRing B] [Group G] [TopologicalSpace G]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Bˣ}
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {r : G →* Point d ν} {f : J → B[X]}
    {a : T} {A : Prescribed Ω d ν} {Y : T → Point d ν}
    {U D : Type u} [Group U] [Group D] [TopologicalSpace U] [TopologicalSpace D]
    {L : T → Type u} {m : Words U L J} {H : Subgroup U} {t : U →* Point d ν}
    {X : LocalValues L d ν} {p₀ : U →* D} {q₁ : G →* D}
    {l : Links m s p₀ q₁} {V : Subalgebra B (Mat ι B)}

abbrev Narrow (V : Subalgebra B (Mat ι B)) (H : Subgroup U) (m : Words U L J)
    (t : U →* Point d ν) (X : LocalValues L d ν) (Y : T → Point d ν)
    (f : J → B[X]) (a : T) :=
  {x : WordRaised H m t X Y f a //
    (∀ i, (Jet.extract (t i) (x.t i)).val ∈ V) ∧
    (∀ i, x.U₀ i = embedPoint d ν (Y i))}

variable (h : Connection l H t r X A) (he : Equations s r A Y f) (ha : Y a = 1)
    (x : Narrow V H m t X Y f a)

theorem narrow_support (g : G) :
    ((recover he ha (h.equiv x.val)).z.val g).val ∈ V := by
  obtain ⟨i,hi⟩ := l.words.surjective (q₁ g)
  have hrel : Related p₀ q₁ x.val (h.equiv x.val) := (toActual h x.val).choose_spec
  change (Jet.extract (r g) ((h.equiv x.val).t g)).val ∈ V
  rw [← h.matching i g hi,← hrel.1 i g hi]
  exact x.property.1 i

theorem narrow_frames (i : T) :
    (recover he ha (h.equiv x.val)).frame i = 0 := by
  have hrel : Related p₀ q₁ x.val (h.equiv x.val) := (toActual h x.val).choose_spec
  change -Jet.extract (Y i) ((h.equiv x.val).U i) = 0
  rw [← hrel.2.1,x.property.2,← shift_zero,extract_shift,neg_zero]

def narrowData : SubDual.Small V s r f a :=
  ⟨(arithmeticEquiv he ha).symm (h.equiv x.val),narrow_support h he ha x,narrow_frames h he ha x⟩

theorem narrow_inj : Function.Injective (narrowData (V := V) h he ha) := by
  intro x y e
  exact Subtype.ext (h.equiv.injective ((arithmeticEquiv he ha).symm.injective
    (congrArg Subtype.val e)))

end BUFM.SectionNine

end
end


-- Positive.WordDirection
section



/-! # First variations with fixed local word values and fixed frames -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν} (D : Differential l s) (f : R →+* B)
    (hv : ∀ z, D.d (ν z).val = 0)

open Polynomial
variable [IsLocalRing S] [IsLocalRing B] [TopologicalSpace G]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

structure WordModel (r : G →* Point d ν) (H : Subgroup G) (m : Words G L J) (g : J → S[X]) : Prop where
  adic : AdicPoints r
  kernel : H ≤ r.ker
  marks : ∀ j, MarkedAt (r (m.frob j)) (r (m.inertia j)) (g j)

variable (M : WordModel r H m g) (ha : Y a = 1)
    (O : WordEquations m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)))
    (hz : ∀ i x, (r (m.localWord i x)).mat.val.map D.d = 0)

include M O hz in
theorem raised_eq :
    WordEquations m ((along d D f hv).comp r) (values X) (embedPoint d _ ∘ Y)
      (fun j ↦ (g j).map (combine (reduceDiff D f))) := by
  refine ⟨M.adic.specialize _ _,fun i ↦ O.tag i,?_,fun j ↦ (M.marks j).base _ _⟩
  intro i x
  rw [MonoidHom.comp_apply,along_fixed D f hv _ (hz i x)]
  change embedPoint d _ (((specialize d (f.comp s) ν).comp r) (m.localWord i x)) = _
  rw [O.at_old,map_mul,map_mul,map_inv]; rfl

def lift_word :
    WordRaised H m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)) a where
  t := (along d D f hv).comp r
  U₀ := embedPoint d _ ∘ Y
  g j := (g j).map (combine (reduceDiff D f))
  eq := raised_eq D f hv M O hz
  kernel i hi := by
    change along d D f hv (r i) = 1
    rw [show r i = 1 from M.kernel hi,map_one]
  anchor := by rw [Function.comp_apply,ha,map_one]
  reduce i := along_red D f hv _
  frame i := project_embed _
  poly j := by rw [Polynomial.map_map]; rfl

end BUFM.SectionNine

end
end


-- Positive.RecordedJets
section


/-! # Detection by global matrices, auxiliary coefficients and fixed coordinates -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing S] [IsLocalRing B] [TopologicalSpace G]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

def Detects (l : Λ →+* S) (r : G →* Point d ν) (g : J → S[X]) (Z₀ : τ → Mat ι S) : Prop :=
  ∀ ⦃B : Type u⦄ [CommRing B] [Finite B] [IsLocalRing B] (u v : S →+* B),
    (∀ a, u (l a) = v (l a)) →
    (∀ x i j, u ((r x).mat.val i j) = v ((r x).mat.val i j)) →
    (∀ j, (g j).map u = (g j).map v) →
    (∀ a i j, u (Z₀ a i j) = v (Z₀ a i j)) → u = v

structure Direction (l : Λ →+* S) (s : S →+* R) (f : R →+* B) (r : G →* Point d ν)
    (m : Words G L J) (V : Subalgebra B (Mat ι B)) (Z₀ : τ → Mat ι S) where
  diff : Differential l s
  scalar : ∀ z, diff.d (ν z).val = 0
  extra : ∀ a, (Z₀ a).map diff.d = 0
  fixed : ∀ i x, (r (m.localWord i x)).mat.val.map diff.d = 0
  support : ∀ x, f.mapMatrix (logAt s diff.d (r x).mat) ∈ V

namespace Direction
variable (M : WordModel r H m g) (ha : Y a = 1)
    (O : WordEquations m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)))
    (v : Direction l s f r m V Z₀)

def record : Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y
    (fun j ↦ (g j).map (f.comp s)) a := by
  refine ⟨lift_word v.diff f v.scalar M ha O v.fixed,?_,fun _ ↦ rfl⟩
  intro x
  change (Jet.extract (specialize d _ ν (r x)) (along d v.diff f v.scalar (r x))).val ∈ V
  rw [along_read]
  exact v.support x

abbrev jet := combine (reduceDiff v.diff f)

omit [TopologicalSpace G] [IsLocalRing S] [IsLocalRing B] [Finite B] [IsNoetherianRing B] in
theorem at_extra (a : τ) (i j : ι) :
    v.jet (Z₀ a i j) = inc B (f (s (Z₀ a i j))) :=
  numbers_ext rfl ((congrArg f (Matrix.ext_iff.mpr (v.extra a) i j)).trans (map_zero _))

end Direction
end BUFM.SectionNine

end
end


-- Positive.RecoverJet
section


/-! # Equality of word lifts determines the complete coefficient jet -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing S] [IsLocalRing B] [TopologicalSpace G]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

variable (M : WordModel r H m g) (ha : Y a = 1)
    (O : WordEquations m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)))

namespace Direction
variable {v w : Direction l s f r m V Z₀}

theorem recover_jet (h : Detects l r g Z₀)
    (he : record M ha O v = record M ha O w) : v.jet = w.jet := by
  apply h
  · intro a
    refine numbers_ext rfl ?_
    exact (congrArg f (v.diff.base a)).trans (congrArg f (w.diff.base a)).symm
  · intro x i j
    exact congrArg (fun z : Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)) a ↦ (z.val.t x).mat.val i j) he
  · intro j
    exact congrArg (fun z : Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)) a ↦ z.val.g j) he
  · exact fun a i j ↦ (v.at_extra a i j).trans (w.at_extra a i j).symm

theorem recover_value (h : Detects l r g Z₀)
    (he : record M ha O v = record M ha O w) (x : S) :
    f (v.diff.d x) = f (w.diff.d x) :=
  congrArg (coef B) (DFunLike.congr_fun (recover_jet M ha O h he) x)

end Direction
end BUFM.SectionNine

end
end


-- Positive.NarrowLower
section



/-! # A lower bound from supported lifts with recoverable coordinates -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G Λ S R B : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group G]
    [CommRing Λ] [CommRing S] [CommRing R] [CommRing B]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ} {μ : Z →* Bˣ}
    {l : Λ →+* S} {s : S →+* R} {f : R →+* B} 

variable [IsNoetherianRing S] [Finite B] [IsNoetherianRing B]
    {r : G →* Point d ν}


open Polynomial
variable [IsLocalRing S] [IsLocalRing B] [TopologicalSpace G]
  {T J : Type u} {a : T} {L : T → Type u} {m : Words G L J} {H : Subgroup G}
  {X : LocalValues L d (induced (f.comp s) ν)} {Y : T → Point d (induced (f.comp s) ν)}
  {g : J → S[X]} {V : Subalgebra B (Mat ι B)}

variable {τ : Type u} {Z₀ : τ → Mat ι S}

variable (M : WordModel r H m g) (ha : Y a = 1)
    (O : WordEquations m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)))

variable {σ F : Type u} [Field F] [Fintype σ] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra R F] [IsFractionRing R F]
    (W : Submodule F (σ → F)) {z : σ → S}

include M ha O in
theorem narrow_lower (hf : Function.Surjective f) (hd : Detects l r g Z₀)
    (hw : ∀ x : vectors R W, ∃ v : Direction l s f r m V Z₀, ∀ i, v.diff.d (z i) = x.val i)
    [Finite (Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y
      (fun j ↦ (g j).map (f.comp s)) a)] :
    Nat.card B ^ finrank F W ≤
      Nat.card (Narrow V H m ((specialize d (f.comp s) ν).comp r) X Y
        (fun j ↦ (g j).map (f.comp s)) a) := by
  choose v hv using hw
  refine tangent_lower W hf (fun x ↦ Direction.record M ha O (v x)) ?_
  intro x y he
  apply _root_.funext
  intro i
  have h := Direction.recover_value M ha O hd he (z i)
  rw [hv,hv] at h
  exact h

end BUFM.SectionNine

end
end


-- Positive.NarrowUpper
section


/-! # Bounding the word lifts by the arithmetic parameter group -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Conormal CompactSupport Jet Polynomial
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z G T J W B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [Finite B] [IsNoetherianRing B] [Group G] [TopologicalSpace G]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Bˣ}
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {r : G →* Point d ν} {f : J → B[X]}
    {a : T} {A : Prescribed Ω d ν} {Y : T → Point d ν}
    {U D : Type u} [Group U] [Group D] [TopologicalSpace U] [TopologicalSpace D]
    {L : T → Type u} {m : Words U L J} {H : Subgroup U} {t : U →* Point d ν}
    {X : LocalValues L d ν} {p₀ : U →* D} {q₁ : G →* D}
    {l : Links m s p₀ q₁} {V : Subalgebra B (Mat ι B)}

variable [Fintype T] [Fintype J] [Fintype W] [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω}
    (R : AtPoint s r f ε tr) (w : SubDual.Stable r V)

theorem narrow_upper (h : Connection l H t r X A) (he : Equations s r A Y f)
    (ha : Y a = 1) [Finite (SubDual.Tangent w.action (SubDual.locals R) a)] :
    Finite (Narrow V H m t X Y f a) ∧
    Nat.card (Narrow V H m t X Y f a) ≤ Nat.card (SubDual.Tangent w.action (SubDual.locals R) a) := by
  have hi := (SubDual.Small.injective (a := a) R w).comp (narrow_inj (V := V) h he ha)
  exact ⟨Finite.of_injective _ hi,Nat.card_le_card_of_injective _ hi⟩

end BUFM.SectionNine

end
end
