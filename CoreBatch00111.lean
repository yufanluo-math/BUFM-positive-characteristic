import CoreBatch00101
import Positive.GenericDual
import BUFM.ForwardChart
import BUFM.SingleDual
import Gen.FlagGap
import Positive.ProperAlgebra
import BUFM.Cosets
import Positive.ImageCardinality
import BUFM.RealCocycles
import BUFM.FibreBound
import Positive.PlaceRanges
import BUFM.TangentProduct
import BUFM.PolarRestriction
import BUFM.PointTest
import BUFM.ActualCover
import Positive.PresentedImage
import BUFM.PointClasses
import Positive.HullCocycle
import BUFM.PolarMap
import Positive.ReadShift


-- Positive.LocalCoordination
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

omit [NumberField F] [Fintype J] [DecidableEq J] in
include hj hf hN in
theorem coset_adapted (hw : Above w x) (hx : (p : OK F) ∈ x.val) (i : J) :
    ∃ b, T.adapted P.twist (localSlice j N w) (inertSlice j w) i b := by
  obtain ⟨y,hy,hs⟩ := coset_prime T hw j V i
  obtain ⟨b,hu,ht⟩ := P.flags y (hs.mpr hx) _ hy
  let a (g : G) (hg : g ∈ localSlice j N w) : localPart (at_coset V j T w i) P.H :=
    ⟨T.jump g i,P.local_action T hj hf hN hg.2 hg.1 i⟩
  have he (g : G) (hg : g ∈ localSlice j N w) :
      (T.slot P.twist i g).val = (U.r (a g hg).val).val :=
    P.twist_local T hj hf hN hg.2 i
  refine ⟨b,fun g hg ↦ ?_,fun g hg hi ↦ ?_⟩
  · rw [he g hg]
    exact hu (a g hg)
  rw [he g hg]
  exact ht (a g hg) (P.local_inertia T hj hf hN hg.2 hi i)

omit [NumberField F] [Fintype J] [DecidableEq J] in
include hj hf hN in
theorem coordinated {H : Subgroup G} (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (hH : H = (epsilon F p).ker.comap j)
    (h : ∀ g : G, ∃ s ∈ inertSlice j w, epsilon F p (j s) = epsilon F p (j g)) :
    Nonempty (T.Coordinated P.twist H (localSlice j N w) (inertSlice j w)) := by
  obtain ⟨o,ho⟩ := T.covers 1
  exact T.coordinate o (P.stationary T hj hf hN)
    (P.coset_adapted T hj hf hN hw hx) (all_motions hH h)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.LocalChartBounds
section




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)

include hf hH L in
theorem orbit_positions (i k : J) (a b : Fin n) :
    HalfAction.coarse (P.model T) H (i,a) (k,b) ↔ T.orbit H i k := by
  have hx := L.special.cuts
  rw [generic,model,T.induced_coeff] at hx
  rw [HalfAction.coarse,← generic_pos,generic,model,T.induced_coeff]
  apply T.coarse hx
  rw [hH,pull hf]
  exact fun i j ↦ generic_pos.mpr (P.full_twist i j)

def LocallyAdapted (C : FlagSum.Chart (HalfAction.coarse (P.model T) H) U.D.D)
    (j : G →* GK F) (N : OpenNormalSubgroup (GK F)) (w : RootIdeal F) :=
  ∀ g ∈ localSlice j N w, C.Fits (P.model T g) ∧ (g ∈ inertSlice j w →
    ∀ i, C.rewritten (P.model T g) i i = 1)

include hj hf hN hH L in
theorem first_chart (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (h : ∀ g : G, ∃ s ∈ inertSlice j w, epsilon F p (j s) = epsilon F p (j g)) :
    ∃ C, P.LocallyAdapted T (H := H) C j N w := by
  obtain ⟨B⟩ := P.coordinated T hj hf hN hw hx hH h
  have hp := P.orbit_positions T hf L hH
  have hu := P.stationary T hj hf hN (w := w)
  exact ⟨B.forward hp U.pos,fun _ hg ↦
    ⟨B.forward_fits hp U.pos hu hg,fun hi ↦ B.forward_unramified hp U.pos hu hg hi⟩⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.Thick
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)

include hf hH in
theorem thick (hn : 2 ≤ n) : GeneralBUFM.Node.Thick L.special.label := by
  haveI := Fin.nontrivial_iff_two_le.mpr hn
  rintro ⟨i,a⟩
  obtain ⟨b,hb⟩ := exists_ne a
  refine ⟨(i,b),fun e ↦ hb (congrArg Prod.snd e.symm),?_⟩
  apply (L.special.equal _ _).mp
  apply (P.orbit_positions T hf L hH i i a b).mpr
  exact (P.orbit_positions T hf L hH i i a a).mp (L.coarse_eq.refl _)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.SpecializedGap
section




/-! # The flag gap on arbitrary saturated image algebras -/
noncomputable section
namespace BUFM.Lattice
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
open GeneralBUFM
variable {K k : Type*} [Field K] [Field k] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    {f : R →+* k}

omit [IsDomain R] [IsFractionRing R K] in
theorem lift_with_zeros (hf : Function.Surjective f)
    (Y : Matrix ι ι k) : ∃ X, f.mapMatrix X = Y ∧ ∀ i j, Y i j = 0 → X i j = 0 := by
  classical
  choose g hg using hf
  refine ⟨Matrix.of (fun i j ↦ if Y i j = 0 then 0 else g (Y i j)),?_,?_⟩
  · ext i j
    simp [apply_ite f,hg]
    exact fun h ↦ h.symm
  intro i j he
  simp [he]

omit [IsDomain R] in
theorem prescribed (hf : Function.Surjective f) (P : ι → ι → Prop) :
    specialize f (positions K P) = positions k P := by
  ext X
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := lifts hf h
    intro i j hij
    have he : algebraMap R K (Y i j) = 0 := (mem_integral.mp hY) i j hij
    change f (Y i j) = 0
    rw [IsFractionRing.injective R K (he.trans (map_zero _).symm),map_zero]
  intro h
  obtain ⟨Y,rfl,hh⟩ := lift_with_zeros hf X
  apply in_fibre
  rw [mem_integral]
  intro i j hij
  exact (show algebraMap R K (Y i j) = 0 by rw [hh i j (h i j hij),map_zero])

open GeneralBUFM.Node
variable {ω κ : Type*} [Fintype ω] [DecidableEq ω] [DecidableEq κ]
    {β : ι → κ} {full : Bool}

omit [IsDomain R] [DecidableEq κ] in
theorem ambient_base (hf : Function.Surjective f) (β : ι → κ) (full : Bool) :
    specialize f (ambient (ω := ω) K β full) = ambient k β full := by
  cases full
  · exact prescribed hf (tri β)
  change specialize f (⊤ : Submodule K (Mat K (Node ι ω))) = ⊤
  rw [← Order.universal, prescribed hf, Order.universal]

theorem strict_gap [IsPrincipalIdealRing R] [Subsingleton ω] (hf : Function.Surjective f)
    (p : Order ι) (ht : Thick β) (w : Tag ι ω → ℤ) (r : ℤ) (hr : 0 ≤ r)
    (hw : ∀ i, r * ((Fintype.card (Node ι ω) : ℤ)^2 + 1) ≤ w i)
    {A : Submodule K (Mat K (Node ι ω))} (ha : A < ambient K β full) (hm : Products A) :
    p.total β full w r (specialize f A) + r ≤ p.total β full w r (ambient k β full) := by
  have hb := strict f ha
  rw [ambient_base hf] at hb
  exact p.flag_gap full ht w r hr hw hb (products hf hm)

end BUFM.Lattice

end
end


-- Positive.RankBounds
section



/-! # Opposite rank inequalities for the local and real terms -/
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

omit [IsDomain R] [IsFractionRing R K] in
theorem mono (f : R →+* k) (h : A ≤ B) : specialize f A ≤ specialize f B :=
  fibre_le f (fun _ hx ↦ h hx)

theorem bound_inf [IsPrincipalIdealRing R] (f : R →+* k) (A B : Submodule K (Matrix ι ι K)) :
    finrank K (A ⊓ B : Submodule K (Matrix ι ι K)) ≤
      finrank k (specialize f A ⊓ specialize f B : Submodule k (Matrix ι ι k)) := by
  rw [← rank_specialize f (A ⊓ B : Submodule K (Matrix ι ι K))]
  exact Submodule.finrank_mono (le_inf (mono f inf_le_left) (mono f inf_le_right))

omit [IsDomain R] [IsFractionRing R K] in
theorem transfer_map {g : Matrix ι ι K →ₗ[K] Matrix ι ι K} {l : Matrix ι ι R →ₗ[R] Matrix ι ι R}
    {d : Matrix ι ι k →ₗ[k] Matrix ι ι k}
    (hg : ∀ X, g ((algebraMap R K).mapMatrix X) = (algebraMap R K).mapMatrix (l X))
    (hd : ∀ X, d (f.mapMatrix X) = f.mapMatrix (l X))
    (A : Submodule K (Matrix ι ι K)) :
    (specialize f A).map d ≤ specialize f (A.map g) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  change d (f.mapMatrix X.val) ∈ specialize f (A.map g)
  rw [hd]
  apply in_fibre
  exact (mem_integral.mpr ⟨_,X.property,hg X.val⟩)

theorem bound_map [IsPrincipalIdealRing R] {g : Matrix ι ι K →ₗ[K] Matrix ι ι K}
    {l : Matrix ι ι R →ₗ[R] Matrix ι ι R} {d : Matrix ι ι k →ₗ[k] Matrix ι ι k}
    (hg : ∀ X, g ((algebraMap R K).mapMatrix X) = (algebraMap R K).mapMatrix (l X))
    (hd : ∀ X, d (f.mapMatrix X) = f.mapMatrix (l X))
    (A : Submodule K (Matrix ι ι K)) :
    finrank k ((specialize f A).map d) ≤ finrank K (A.map g) := by
  rw [← rank_specialize f (A.map g)]
  exact Submodule.finrank_mono (transfer_map hg hd A)

def realNorm (P Q : Matrix ι ι R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := X - P * Xᵀ * Q
  map_add' X Y := by rw [transpose_add,mul_add,add_mul]; abel
  map_smul' a X := by rw [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl

omit [IsDomain R] in
theorem mapped_norm (f : R →+* S) (P Q X : Matrix ι ι R) :
    realNorm (f.mapMatrix P) (f.mapMatrix Q) (f.mapMatrix X) = f.mapMatrix (realNorm P Q X) := by
  change _ - _ = f.mapMatrix (X - P * Xᵀ * Q)
  rw [map_sub,map_mul,map_mul]
  rfl

theorem permutation_norm (s : Equiv.Perm ι) (h : Function.Involutive s) :
    realNorm (Pattern.perm s) (Pattern.perm s) = skew k s := by
  apply LinearMap.ext
  intro X
  change X - _ = X - _
  congr 1
  ext i j
  rw [Pattern.perm_apply,Matrix.mul_apply]
  have he (x : ι) : i = s x ↔ x = s i :=
    ⟨fun e ↦ by rw [e];exact (h x).symm,fun e ↦ by rw [e];exact (h i).symm⟩
  simp [Pattern.perm,he,ite_mul]

theorem real_bound [IsPrincipalIdealRing R] (P Q : Matrix ι ι R)
    (s : Equiv.Perm ι) (h : Function.Involutive s)
    (hP : f.mapMatrix P = Pattern.perm s) (hQ : f.mapMatrix Q = Pattern.perm s)
    (A : Submodule K (Matrix ι ι K)) :
    finrank k ((specialize f A).map (skew k s)) ≤
      finrank K (A.map (realNorm ((algebraMap R K).mapMatrix P) ((algebraMap R K).mapMatrix Q))) := by
  apply bound_map (mapped_norm (algebraMap R K) P Q)
  rw [← permutation_norm s h,← hP]
  have he := hQ.trans hP.symm
  exact fun X ↦ he ▸ mapped_norm f P Q X

end BUFM.Lattice

end
end


-- Positive.AllReal
section


/-! # Comparison between different real lifts -/
noncomputable section
namespace BUFM.Lattice
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
open GeneralBUFM
variable {K : Type*} [Field K] {P Q U V : Matrix ι ι K}
    {A : Submodule K (Matrix ι ι K)}

theorem norm_times (hp : Pᵀ = P) (hi : Q * P = 1) (X : Matrix ι ι K) :
    realNorm P Q X * P = X * P - (X * P)ᵀ := by
  change (X - P * Xᵀ * Q) * P = _
  rw [sub_mul,Matrix.mul_assoc _ Q P,hi,mul_one,transpose_mul,hp]

theorem compare_real (hm : Products A)
    (hp : Pᵀ = P) (hu : Uᵀ = U) (hi : Q * P = 1) (hj : P * Q = 1)
    (hk : V * U = 1) (h : P * V ∈ A) :
    finrank K (A.map (realNorm P Q)) ≤ finrank K (A.map (realNorm U V)) := by
  have hx : (A.map (realNorm P Q)) ≤
      (A.map (realNorm U V)).map (LinearMap.mulRight K (U * Q)) := by
    rintro _ ⟨X,hX,rfl⟩
    refine ⟨_,⟨_,hm hX h,rfl⟩,?_⟩
    rw [LinearMap.mulRight_apply,← Matrix.mul_assoc,norm_times hu hk,
      Matrix.mul_assoc X (P * V) U,Matrix.mul_assoc P V U,hk,mul_one,
      ← norm_times hp hi,Matrix.mul_assoc,hj,mul_one]
  exact (Submodule.finrank_mono hx).trans (Submodule.finrank_map_le _ _)

theorem all_real (hm : Products A)
    (hp : Pᵀ = P) (hu : Uᵀ = U) (hi : Q * P = 1) (hj : P * Q = 1)
    (hk : V * U = 1) (hl : U * V = 1) (h : P * V ∈ A) (h' : U * Q ∈ A) :
    finrank K (A.map (realNorm P Q)) = finrank K (A.map (realNorm U V)) :=
  le_antisymm (compare_real hm hp hu hi hj hk h) (compare_real hm hu hp hk hl hi h')

end BUFM.Lattice

end
end


-- Positive.RealOrder
section





/-! # A lower bound for the Euler factor of a real place -/
noncomputable section
namespace BUFM.Lattice
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {k : Type*} [Field k] {f : R →+* k} 

open CompactSupport
variable [IsLocalHom f] [Finite R] {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {M : Type u} [AddCommGroup M] [Module R M]
    {A : Action G M} {B : Submodule k (Matrix ι ι k)}

theorem real_order (hf : Function.Surjective f) (P Q : Matrix ι ι R)
    (read : M →ₗ[R] Matrix ι ι R) (hi : Function.Injective read)
    (hl : ∀ X ∈ B, ∃ Y, f.mapMatrix (read Y) = X)
    (c : G) (hc : c*c = 1) (hn : c ≠ 1) (hd : ∀ g, g = 1 ∨ g = c)
    (ha : ∀ x, read (x + A c x) = realNorm P Q (read x)) :
    Nat.card R ^ finrank k (B.map (realNorm (f.mapMatrix P) (f.mapMatrix Q))) *
      Nat.card (cocycles A) ≤ Nat.card M := by
  let L := (realNorm P Q).comp read
  have hL (x : M) : x + A c x = 0 ↔ x ∈ LinearMap.ker L := by
    rw [← hi.eq_iff,ha,map_zero]
    rfl
  have he : Nat.card (Anti A c) = Nat.card (LinearMap.ker L) :=
    Nat.card_congr (Equiv.subtypeEquivRight hL)
  have hm := FiniteTest.card_quot (LinearMap.ker L)
  rw [Nat.card_congr (LinearMap.quotKerEquivRange L).toEquiv] at hm
  rw [Nat.card_congr (Equiv.ofBijective _ (realEval_bijective A c hc hn hd)),he,hm]
  apply Nat.mul_le_mul_right
  apply card_lift hf
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨Y,rfl⟩ := hl _ hX
  exact ⟨L Y,⟨Y,rfl⟩,(mapped_norm f P Q _).symm⟩

end BUFM.Lattice

end
end


-- Positive.ProductUpper
section




/-! # An upper bound for the product of local parameter orders -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (old aux infinity Markers Variables)
variable {T J W : Type u} [Fintype T] [Fintype J] [Fintype W]

theorem product_upper (u : (T ⊕ J ⊕ W) → ℕ) {m b n : ℕ} (loss : W → ℕ)
    (ht : ∀ a, u (old a) = m) (hj : ∀ j, u (aux j) = m * b ^ n)
    (hw : ∀ i, u (infinity i) * b ^ loss i ≤ m) :
    (∏ v, u v) * b ^ (∑ i, loss i) ≤ m ^ Fintype.card (T ⊕ J ⊕ W) * b ^ (n * Fintype.card J) := by
  have h : (∏ i, u (infinity i)) * b ^ (∑ i, loss i) ≤ m ^ Fintype.card W := by
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod' (fun i _ ↦ hw i)).trans_eq
      (by rw [Finset.prod_const,Finset.card_univ])
  have he :
      (∏ v, u v) = (∏ a, u (old a)) * ((∏ j, u (aux j)) * ∏ i, u (infinity i)) := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  rw [he,mul_assoc,mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  apply le_of_eq
  rw [Fintype.card_sum,Fintype.card_sum,pow_add,pow_add,pow_mul]
  simp_rw [ht,hj,Finset.prod_const,Finset.card_univ,mul_pow]
  simp only [mul_assoc,mul_comm,mul_left_comm]

end BUFM.SubDual

end
end


-- Positive.TangentUpper
section


/-! # A framed Greenberg--Wiles inequality for a general subalgebra -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

open BUFM.Polar (old aux infinity Markers Variables)
variable {ι G T J W B : Type u} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
    [CommRing B] {C : Subalgebra B (Mat ι B)} {Ω : Places G (T ⊕ J ⊕ W)} {A : Action G ↥C}

variable [Fintype T] [Fintype J] [Fintype W] {Z : Type u} [AddCommGroup Z] {D : Action G Z}
    {tr : Trace (W := Z) Ω} [Finite B] {r : LocalMatrices Ω ι B}

theorem tangent_upper (gw : GreenbergWiles A D Ω tr)
    (hc : IsLocallyConstant A)
    (ha : ∀ j, AdjointThrough (A.comp (Ω.i (aux j))) (MonoidHom.id _) (r.ρ j))
    (hp : ∀ j, r.ρ j (r.s.τ j) = 1 + aeval (r.ρ j (r.s.φ j)) (r.f j))
    (loss : W → ℕ)
    (hj : ∀ j, Nat.card (markParams A r j) =
      Nat.card ↥C * Nat.card B ^ Fintype.card ι)
    (hi : ∀ i, Nat.card (cocycles (A.comp (Ω.i (infinity i)))) * Nat.card B ^ loss i ≤
      Nat.card ↥C) (a : T) :
    Nat.card (Tangent A r a) * Nat.card (invariants (dual A D)) *
      Nat.card B ^ (∑ i, loss i) ≤
    Nat.card (dualClasses A D Ω tr (localChoices A r)) *
      Nat.card B ^ (Fintype.card ι * Fintype.card J) := by
  let t := Fintype.card (T ⊕ J ⊕ W)
  let M := Nat.card ↥C
  let Y := Nat.card (dualClasses A D Ω tr (localChoices A r))
  let b := Nat.card B
  let e := Fintype.card ι * Fintype.card J
  let u := fun v ↦ Nat.card (atSlot A r v).E
  have h := gw.framed hc (allowed A r) (parameters hc ha hp) (first_frame A r a)
  have he := product_upper u (m := M) (b := b) (n := Fintype.card ι) loss
    (fun _ ↦ rfl) hj hi
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := ↥C)) t)
  rw [mul_right_comm _ (Nat.card B ^ _)]
  have h₁ : Nat.card (Tangent A r a) * Nat.card (invariants (dual A D)) *
      Nat.card ↥C ^ t = Y * ∏ v, u v := h
  rw [h₁,mul_assoc]
  change Y * ((∏ v, u v) * b ^ (∑ i, loss i)) ≤ Y * b ^ e * M ^ t
  exact (Nat.mul_le_mul_left _ he).trans_eq (show Y * (M ^ t * b ^ e) = _ by ac_rfl)

end BUFM.SubDual

end
end


-- Positive.PolarSubspace
section




/-! # Restricting the polarized action to a coefficient algebra -/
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
    [Linked P U] {r : G →* Point d ν}

def Stable (r : G →* Point d ν) (U : Subalgebra B (Mat ι B)) :=
  ∀ g X, X ∈ U → adj d ν (r g) X ∈ U

variable (w : Stable r U)
def Stable.action (w : Stable r U) : Action G ↥U where
  toFun g := (LinearMap.codRestrict U.toSubmodule
    ((adj d ν (r g)).comp U.toSubmodule.subtype)
    (fun X ↦ w g _ X.property)).toAddMonoidHom
  map_one' := by
    apply AddMonoidHom.ext
    intro X
    apply Subtype.ext
    change adj d ν (r 1) X.val = X.val
    rw [map_one,map_one]; rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro X
    apply Subtype.ext
    change adj d ν (r (g*h)) X.val = adj d ν (r g) (adj d ν (r h) X.val)
    rw [map_mul,map_mul]; rfl

theorem Stable.linear (g : G) (b : B) (x : U) :
    w.action g (b • x) = b • w.action g x :=
  Subtype.ext (map_smul (adj d ν (r g)) b x.val)

theorem Stable.trivial {g : G} (he : r g = 1) : w.action g = 1 := by
  apply AddMonoidHom.ext
  intro X
  apply Subtype.ext
  change adj d ν (r g) X.val = X.val
  rw [he,map_one];rfl

theorem Stable.continuous [TopologicalSpace G] (hr : IsLocallyConstant r) :
    IsLocallyConstant w.action := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨_,hr.isOpen_fiber (r g),rfl,fun x hx ↦ ?_⟩
  apply AddMonoidHom.ext
  intro X
  apply Subtype.ext
  change adj d ν (r x) X.val = adj d ν (r g) X.val
  rw [show r x = r g from hx]

def Stable.detected [TopologicalSpace G] (hr : IsLocallyConstant r) :
    Detected w.action (Point d ν) :=
  ⟨r,hr,w.continuous hr,w.trivial⟩

end BUFM.SubDual

end
end


-- Positive.PolarCoordinates
section


/-! # Dual coordinates on the stable subalgebra -/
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

variable {n : ℕ} [NeZero n] (w : Stable r U) (ε : G →* ZMod n) (hn : (n : B) = 0)

omit [IsNoetherianRing B] in
theorem support_iff (P : Projector ι B) (U : Subalgebra B (Mat ι B)) [Linked P U]
    (X : Mat ι B) : On P X ↔ X ∈ U := Linked.link X

def Stable.system (P : Projector ι B) [Linked P U] :
    Coordinates P w.action (twisted r ε hn) ε where
  read := U.toSubmodule.subtype
  write := LinearMap.codRestrict U.toSubmodule (mask P)
    (fun X ↦ (support_iff P U _).mp (on_mask _ X))
  support X := (support_iff P U _).mpr X.property
  left X := Subtype.ext (mask_eq ((support_iff P U _).mpr X.property))
  right _ hX := mask_eq hX
  preserves g X hx := (support_iff P U _).mpr (U.smul_mem
    (w g X ((support_iff P U _).mp hx)) (scalar ε hn g))
  twist g X hx := by
    apply Subtype.ext
    change mask P (scalar ε hn g⁻¹ • adj d ν (r g⁻¹) X) =
      (ε g).val • adj d ν (r g⁻¹) (mask P X)
    have he := (support_iff P U _).mpr (w g⁻¹ X ((support_iff P U _).mp hx))
    rw [map_smul,mask_eq hx,mask_eq he,Polar.scalar,inv_inv,
      ZMod.castHom_apply,ZMod.cast_eq_val,Nat.cast_smul_eq_nsmul]

variable {Δ : Type*} [Group Δ] (q : G →* Δ) (ht : ∀ g : q.ker, (r g.val).tag = 1)

omit [IsNoetherianRing B] in
theorem linked_order (P : Projector ι B) (U : Subalgebra B (Mat ι B)) [Linked P U] : Order P :=
  ⟨(support_iff P U _).mpr (one_mem _),fun hx hy ↦ (support_iff P U _).mpr
    (mul_mem ((support_iff P U _).mp hx) ((support_iff P U _).mp hy))⟩

omit [NeZero n] in
include w in
theorem Stable.kernel (P : Projector ι B) [Linked P U]
    (hq : Function.Surjective q) (hε : ∀ g : q.ker, ε g.val = 1)
    (hr : ∀ x, representation r q ht x ∈ U) :
    KernelAction P q (representation r q ht) (twisted r ε hn) where
  order := linked_order P U
  onto := hq
  matrices g := (support_iff P U _).mpr (hr g)
  preserves g X hx := (support_iff P U _).mpr (U.smul_mem
    (w g X ((support_iff P U _).mp hx)) (Polar.scalar ε hn g))
  kernel g X _ := Polar.at_identity r ε hn (ht g) (hε g) X

end BUFM.SubDual

end
end


-- Positive.PolarSigns
section


/-! # Signs and conjugation in the restricted representation -/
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

open BUFM.Polar (adj_inverse adj_inverse_neg inv_pos inv_neg act)
variable {n : ℕ} (ρ : G →* Point d ν) (ε : G →* ZMod n) (hn : (n : B) = 0)
    {Δ : Type*} [Group Δ] (q : G →* Δ) (ht : ∀ g : q.ker, (ρ g.val).tag = 1)
theorem positive_tag (g : G) (hp : d.δ (ρ g).tag = 1) :
    Plus P q (representation ρ q ht) (twisted ρ ε hn) g := by
  refine ⟨(ρ g).mat,Polar.scalar ε hn g⁻¹,fun x ↦ ?_,fun X _ ↦ ?_⟩
  · rw [Polar.conjugation,act,if_pos hp]
    rfl
  · change Polar.scalar ε hn g⁻¹ • adj d ν (ρ g⁻¹) X = _
    rw [map_inv,adj_inverse _ _ hp]

theorem negative_tag (g : G) (hp : d.δ (ρ g).tag = -1) :
    Minus P q (representation ρ q ht) (twisted ρ ε hn) g := by
  refine ⟨(ρ g).mat,-Polar.scalar ε hn g⁻¹,fun x ↦ ?_,fun X _ ↦ ?_⟩
  · rw [Polar.conjugation,act,if_neg (show d.δ (ρ g).tag ≠ 1 by omega),ht,map_one]
    change (ρ g).mat.val * ((1 : B) • (ρ x.val⁻¹).mat.invᵀ) * (ρ g).mat.inv = _
    rw [one_smul,map_inv,inv_pos _ (by rw [ht,map_one])]
    rfl
  · change Polar.scalar ε hn g⁻¹ • adj d ν (ρ g⁻¹) X = _
    rw [map_inv,adj_inverse_neg _ _ hp,neg_smul,smul_neg]


theorem signs (g : G) :
    Plus P q (representation ρ q ht) (twisted ρ ε hn) g ∨
      Minus P q (representation ρ q ht) (twisted ρ ε hn) g :=
  (sign_cases d.δ (ρ g).tag).imp (positive_tag ρ ε hn q ht g) (negative_tag ρ ε hn q ht g)

end BUFM.SubDual

end
end


-- Positive.RestrictDepth
section



/-! # The correction exponent decreases on a direct summand -/
noncomputable section
namespace BUFM.SubDual
open Matrix IsLocalRing CompactSupport Tame Polynomial Characters Induction
open BUFM.Dual (Mat Form)
universe u v w
set_option maxHeartbeats 1200000

theorem smaller_depth {Γ Q A B : Type*} [Group Γ] [TopologicalSpace Γ]
    {p n : ℕ} {O : OpenSubgroup Γ} [Finite B]
    (i : A → B) (hi : Function.Injective i) :
    depth p n O A Q ∣ depth p n O B Q := by
  classical
  haveI : Finite A := Finite.of_injective i hi
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  apply Nat.mul_dvd_mul_right
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (Fintype.card_le_of_injective i hi)

theorem reduced_depth {Γ Q D A B X : Type*} [Group Γ] [TopologicalSpace Γ]
    {p n : ℕ} {O : OpenSubgroup Γ} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]
    [Monoid D] [Finite (B →+ X)] {z : D}
    (l : B →+ A) (hl : Function.Surjective l)
    (h : ∃ x, x ^ depth p n O (B →+ X) Q = z) :
    ∃ x, x ^ depth p n O (A →+ X) Q = z := by
  obtain ⟨x,hx⟩ := h
  have hi : Function.Injective (fun y : A →+ X ↦ y.comp l) := by
    intro y w e
    apply AddMonoidHom.ext
    intro t
    obtain ⟨b,rfl⟩ := hl t
    exact DFunLike.congr_fun e b
  obtain ⟨a,ha⟩ := smaller_depth (n := n) (p := p) (O := O) (Q := Q) _ hi
  exact ⟨x^a,by rw [← pow_mul,mul_comm,← ha,hx]⟩

end BUFM.SubDual

end
end


-- Positive.KernelAtMarks
section





/-! # The full local image lies in the image of the cyclotomic kernel -/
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
    (H : AtPoint s r f ε tr) (E : AtPoint.Tests (C := C) s r ε α b)

def locals (H : AtPoint s r f ε tr) : LocalMatrices Ω ι B where
  s := s
  ρ j := ordinaryMatrix r (Ω.i (aux j)) (H.marking j).trivial
  f := f

variable [Finite Z] [Finite B]
include H E in
theorem kernel_at_mark (j : J) (g : Ω.D (aux j)) :
    r (Ω.i (aux j) g) ∈ E.q.ker.map r := by
  let TD := dual ((Polar.restricted d ν).comp r) (cyclo (Additive Cˣ) ε b)
  obtain ⟨ψ,_,hr,_⟩ := E.base.adjust (A := TD) E.onto r E.deep
  let m := H.marking j
  have hp : ∃ k : ℕ, r (Ω.i (aux j) (s.τ j))^(p^k) = 1 := by
    refine ⟨2*b,?_⟩
    obtain ⟨hz',he'⟩ := Polar.power_one _ (H.marked j).tame (p^(2*b))
    refine Point.ext hz' (Units.ext ?_)
    rw [he',(H.marked j).poly,polynomial_order H.precision.uniformizer H.precision.nil
      H.precision.bound _ (H.small j),Point.mat_one,Units.val_one]
  exact tame_in m.onto m.unramified (H.continuous.comp_continuous (Ω.cont (aux j)))
    m.presentation hp m.relation (E.q.ker.map r)
    ⟨(ψ j).val,(ψ j).property,hr j⟩ ⟨s.inertia j,E.unram j,rfl⟩ g

theorem local_mem (hU : ∀ x, representation r E.q E.tags x ∈ U)
    (j : J) (g : Ω.D (aux j)) : (locals H).ρ j g ∈ U := by
  obtain ⟨x,hx,he⟩ := kernel_at_mark H E j g
  change (r (Ω.i (aux j) g)).mat.val ∈ U
  rw [← he]
  exact hU ⟨x,hx⟩

end BUFM.SubDual

end
end


-- Positive.StableHull
section




/-! # Polarized stability and its compatibility with the coefficient change -/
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

open BUFM.Dual (conjH)
variable {Δ : Type u} [Group Δ] (q : G →* Δ) (ht : ∀ g : q.ker, (r g.val).tag = 1)

theorem stable_hull : Stable r (Lattice.hull (representation r q ht)) := by
  intro g X hx
  refine Lattice.normalizes (representation r q ht) (adj d ν (r g)) ?_ hx
  intro h
  rcases sign_cases d.δ (r g).tag with hg|hg
  · have he : adj d ν (r g) (representation r q ht h) =
        representation r q ht (conjH q g h) := by
      rw [Point.adj_val,Point.parity_pos hg,Polar.conjugation,Polar.act,if_pos hg]
      rfl
    rw [he]
    exact Lattice.gen_mem _ _
  · have he : adj d ν (r g) (representation r q ht h) =
        -representation r q ht (conjH q g h⁻¹) := by
      rw [Point.adj_val,Point.parity_neg hg,Matrix.mul_neg,Matrix.neg_mul,Polar.conjugation,
        Polar.act,if_neg (show d.δ (r g).tag ≠ 1 by omega),ht,map_one]
      change _ = -((r g).mat.val * ((1 : B) • (r h.val⁻¹).mat.invᵀ) * (r g).mat.inv)
      rw [one_smul,map_inv,Polar.inv_pos _ (by rw [ht,map_one])]
      rfl
    rw [he]
    exact neg_mem (Lattice.gen_mem _ _)

theorem hull_inside (X) (hx : X ∈ Lattice.hull (representation r q ht)) :
    Pattern.On M X := by
  have he : (Lattice.hull (representation r q ht)).toSubmodule ≤ Pattern.supported M B :=
    Submodule.span_le.mpr (by rintro _ ⟨h,rfl⟩; exact Polar.support_at r (ht h))
  exact he hx

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {μ : Z →* Sˣ}
  (f : B →+* S) (hf : ∀ z, f (ν z).val = (μ z).val)

theorem change_adj (x : Point d ν) (X : Mat ι B) :
    f.mapMatrix (adj d ν x X) = adj d μ (Point.map d f hf x) (f.mapMatrix X) := by
  rw [Point.adj_val,Point.adj_val,Point.map_val,Point.map_inv_val,map_mul,map_mul]
  rcases sign_cases d.δ x.tag with h|h
  · rw [Point.parity_pos h,Point.parity_pos (x := Point.map d f hf x) (by rwa [Point.map_tag])]
  · rw [Point.parity_neg h,Point.parity_neg (x := Point.map d f hf x) (by rwa [Point.map_tag]),map_neg]
    rfl

end BUFM.SubDual

end
end


-- Positive.ScalarJet
section



/-! # Changing a polarized point by a derivation on the prime ring -/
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

abbrev specialize (d : Symmetry P Z) (t : S →+* B) (ν : Z →* Sˣ) :=
  Point.map d (ν := ν) (μ := induced t ν) t (fun _ ↦ rfl)

variable (d) in
abbrev along (hv : ∀ z, D.d (ν z).val = 0) :
    Point d ν →* Point d (up (induced (f.comp s) ν)) :=
  Point.map d (combine (reduceDiff D f)) (fun z ↦ numbers_ext rfl
    ((congrArg f (hv z)).trans (map_zero f)))

theorem along_red (x : Point d ν) :
    (extn d (induced (f.comp s) ν)).pr (along d D f hv x) =
      specialize d (f.comp s) ν x :=
  Point.ext rfl (Units.ext (Matrix.ext fun _ _ ↦ rfl))

theorem along_read (x : Point d ν) :
    (Jet.extract (specialize d (f.comp s) ν x) (along d D f hv x)).val =
      f.mapMatrix (logAt s D.d x.mat) := by
  rw [extract_val _ _ (along_red D f hv x),logAt_map]; rfl

theorem along_fixed (x : Point d ν) (h : x.mat.val.map D.d = 0) :
    along d D f hv x = embedPoint d (induced (f.comp s) ν) (specialize d (f.comp s) ν x) := by
  refine Point.ext rfl (Units.ext (Matrix.ext fun i j ↦ numbers_ext rfl ?_))
  exact (congrArg f (Matrix.ext_iff.mpr h i j)).trans (map_zero _)

end BUFM.SectionNine

end
end
