import CoreBatch00285
import CoreBatch00388
import CoreBatch10277
import CoreBatch10304
import BUFM.QuadraticSign
import CoreBatch10272
import CoreBatch00260
import CoreBatch10340
import CoreBatch00296
import CoreBatch10302


-- Positive.BasisFromFermatMultiplicities
section




/-! # Choosing one vector on each surviving character line -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

variable {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ρ : G →* Module.End F V} {c : I → G →* Fˣ}

def Multiplicities (ρ : G →* Module.End F V) (c : I → G →* Fˣ) : Prop :=
  ∀ a, finrank F (Diamond.weight ρ a) = if a ∈ Set.range c then 1 else 0

omit [Fintype G] [DecidableEq I] in
theorem Multiplicities.lines (h : Multiplicities ρ c) :
    ∃ b : I → V, ∀ i, b i ∈ Diamond.weight ρ (c i) ∧ b i ≠ 0 ∧
      ∀ y ∈ Diamond.weight ρ (c i), ∃ a : F, a • b i = y := by
  refine (Classical.skolem (p:=fun i (x : V) ↦ x ∈ Diamond.weight ρ (c i) ∧ x ≠ 0 ∧
      ∀ y ∈ Diamond.weight ρ (c i), ∃ a : F, a • x = y)).mp ?_
  intro i
  have hr := h (c i)
  rw [if_pos (Set.mem_range_self i)] at hr
  have hn : Diamond.weight ρ (c i) ≠ ⊥ :=
    fun e ↦ one_ne_zero (hr.symm.trans (Submodule.finrank_eq_zero.mpr e))
  obtain ⟨b,hb,hn⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨b,hb,hn,fun y hy ↦ ?_⟩
  let v : Diamond.weight ρ (c i) := ⟨b,hb⟩
  have hne : v ≠ 0 := fun e ↦ hn (congrArg Subtype.val e)
  have hspan := (finrank_eq_one_iff_of_nonzero v hne).mp hr
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show (⟨y,hy⟩ : Diamond.weight ρ (c i)) ∈ Submodule.span F {v} by rw [hspan];trivial)
  exact ⟨a,congrArg Subtype.val ha⟩

omit [Fintype G] [DecidableEq I] in
theorem Multiplicities.other (h : Multiplicities ρ c) (a : G →* Fˣ) (ha : a ∉ Set.range c) :
    Diamond.weight ρ a = ⊥ :=
  Submodule.finrank_eq_zero.mp ((h a).trans (if_neg ha))

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.CompletenessOfTheCharacterColumns
section


/-! # Completeness and linear independence from the character projectors -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

variable {V : Type u} [AddCommGroup V] [Module F V]
    {ρ : G →* Module.End F V} {c : I → G →* Fˣ} {b : I → V}

def assemble (b : I → V) : (I → F) →ₗ[F] V where
  toFun a := ∑ i, a i • b i
  map_add' a d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,
    RingHom.id_apply,Finset.smul_sum]

theorem assemble_single (i : I) (x : F) :
    assemble b (Pi.single i x) = x • b i := by
  change ∑ j, (Pi.single i x : I → F) j • b j = _
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h ↦ ?_),Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,zero_smul]

variable [CharZero F]
omit [DecidableEq I] in
theorem assemble_injective (hc : Function.Injective c)
    (hb : ∀ i, b i ∈ Diamond.weight ρ (c i)) (hne : ∀ i, b i ≠ 0) :
    Function.Injective (assemble (F:=F) b) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  funext i
  have h := congrArg (Diamond.projector ρ (c i)) (LinearMap.mem_ker.mp ha)
  change Diamond.projector ρ (c i) (∑ j, a j • b j) = _ at h
  rw [map_zero,map_sum,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ ?_),
    map_smul,Diamond.fixed (hb i)] at h
  · exact (smul_eq_zero.mp h).resolve_right (hne i)
  · rw [map_smul,Diamond.vanishes (hc.ne hj) (hb j),smul_zero]

variable [FiniteDimensional F V] [IsAlgClosed F]

theorem Multiplicities.onto (h : Multiplicities ρ c)
    (hb : ∀ i, ∀ y ∈ Diamond.weight ρ (c i), ∃ a : F, a • b i = y) :
    Function.Surjective (assemble (F:=F) b) := by
  letI := Diamond.weights G F
  intro x
  change x ∈ LinearMap.range (assemble (F:=F) b)
  rw [← Diamond.complete ρ x]
  apply Submodule.sum_mem
  intro a _
  have ha := Diamond.projects ρ a x
  by_cases he : a ∈ Set.range c
  · obtain ⟨i,rfl⟩ := he
    obtain ⟨r,hr⟩ := hb i _ ha
    exact ⟨Pi.single i r,(assemble_single i r).trans hr⟩
  · rw [h.other a he,Submodule.mem_bot] at ha
    rw [ha]
    exact Submodule.zero_mem _

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.ExhaustionByFermatTuples
section


/-! # All diagonal characters of a Fermat hypersurface -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

variable {K : Type u} [Field K] {m : ℕ} [NeZero m] {ξ : Kˣ} {α : Type v} [Fintype α]

def label (j : K →+* F) (t : α → ZMod m) : (α → rootsOfUnity m K) →* Fˣ where
  toFun z := Units.mk0 (j (tupleChar (Dwork.DualPair.Integral.Diagonal.eigenvalue
    (RingHom.id K)) t z)) ((map_ne_zero j).mpr (tuple_ne _ t z))
  map_one' := by
    apply Units.ext
    simp only [Units.val_mk0,tuple_one,map_one,Units.val_one]
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mul,Units.val_mk0,tuple_mul,map_mul]

theorem label_injective (j : K →+* F) (hx : IsPrimitiveRoot ξ m) :
    Function.Injective (label (m:=m) (α:=α) j) := by
  intro a b h
  apply tuple_injective (injective_of_differences (separates (RingHom.id K).injective hx))
  exact fun z ↦ j.injective (congrArg Units.val (DFunLike.congr_fun h z))

theorem label_bijective [CharZero F] [IsAlgClosed F] (j : K →+* F)
    (hx : IsPrimitiveRoot ξ m) : Function.Bijective (label (m:=m) (α:=α) j) := by
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (α → rootsOfUnity m K) F).some.toEquiv
  letI := Fintype.ofEquiv _ e.symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨label_injective j hx,?_⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,hx.card_rootsOfUnity',ZMod.card]

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.MatricesFromTheLineDimensions
section


/-! # An inverse pair of simultaneous eigenvector matrices from multiplicities -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

open SinglePlace.Middle
variable [CharZero F] [IsAlgClosed F]
    {r : G →* Matrix W W F} {c : I → G →* Fˣ}

theorem Multiplicities.matrices (h : Multiplicities (linear r) c)
    (hc : Function.Injective c) :
    ∃ (U : Matrix W I F) (L : Matrix I W F), U * L = 1 ∧ L * U = 1 ∧
      ∀ g, r g * U = U * diagonal (fun i ↦ Diamond.value (c i) g) := by
  obtain ⟨b,hb⟩ := h.lines
  let e := LinearEquiv.ofBijective (assemble (F:=F) b)
    ⟨assemble_injective hc (fun i ↦ (hb i).1) (fun i ↦ (hb i).2.1),
     h.onto (fun i ↦ (hb i).2.2)⟩
  refine ⟨LinearMap.toMatrix' e.toLinearMap,LinearMap.toMatrix' e.symm.toLinearMap,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext (fun x ↦ e.apply_symm_apply x)
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    exact LinearMap.ext (fun x ↦ e.symm_apply_apply x)
  · intro g
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change linear r g (∑ i, x i • b i) =
      ∑ i, (diagonal (fun j ↦ Diamond.value (c j) g) *ᵥ x) i • b i
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,(hb i).1 g,Matrix.mulVec_diagonal,smul_smul,mul_comm]

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.RanksBeforeDescent
section



/-! # Selecting the nonzero characters in an arbitrary order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

open SinglePlace.Middle
variable {T : Type w} {r : G →* Matrix W W F}
    {d : T → G →* Fˣ} {p : T → Prop}

def Ranks (r : G →* Matrix W W F) (d : T → G →* Fˣ) (p : T → Prop) : Prop :=
  ∀ t, finrank F (Diamond.weight (linear r) (d t)) = if p t then 1 else 0

omit [Fintype G] [DecidableEq I] in
theorem Ranks.multiplicities (hr : Ranks r d p) (hd : Function.Bijective d)
    (e : I → T) (hp : ∀ t, p t ↔ t ∈ Set.range e) :
    Multiplicities (linear r) (d ∘ e) := by
  intro x
  obtain ⟨t,rfl⟩ := hd.surjective x
  have h : d t ∈ Set.range (d ∘ e) ↔ p t := by
    rw [hp]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,hd.injective hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩
  rw [hr t]
  simp only [h]

def survives {m : ℕ} {α : Type v} [Fintype α] (t : α → ZMod m) : Prop :=
  (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0

variable {m : ℕ} [NeZero m] {α : Type v} [Fintype α]

theorem all_survivors (t : α → ZMod m) :
    survives t ↔ t ∈ Set.range (Characters.val : Characters α m → α → ZMod m) :=
  ⟨fun ht ↦ ⟨⟨t,ht⟩,rfl⟩,by rintro ⟨i,rfl⟩;exact i.prop⟩

theorem lifted_survivors (t : α → ZMod m) :
    survives t ↔ t ∈ Set.range (fun x : ULift.{u} (Characters α m) ↦ x.down.val) :=
  ⟨fun ht ↦ ⟨⟨⟨t,ht⟩⟩,rfl⟩,by rintro ⟨i,rfl⟩;exact i.down.prop⟩

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.ComplexDiagonalizationOfTheBettiGroup
section



/-! # The integral matrix action in a basis of the multiplicity-one characters -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal
open Control.Adeles.Pieces
open scoped Classical
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 410000
variable {G F W : Type u} [CommGroup G] [Fintype G] [Field F] [Fintype W] [DecidableEq W]
    {I : Type v} [Fintype I] [DecidableEq I]

variable {K : Type u} [Field K] {T : Type w} {d : T → G →* Fˣ}
    {p : T → Prop} {r : G →* Matrix W W ℤ} [CharZero F] [IsAlgClosed F]

theorem Ranks.basis (hr : Ranks (bettiAt F r) d p) (hd : Function.Bijective d)
    (e : I → T) (hi : Function.Injective e) (hp : ∀ t, p t ↔ t ∈ Set.range e)
    (j : K →+* ℂ) (eig : G → I → K) (φ : F →+* ℂ)
    (he : ∀ g i, φ (Diamond.value (d (e i)) g) = j (eig g i)) :
    Nonempty (ComplexBasis (bettiAt K r) eig j) := by
  obtain ⟨U,L,hU,hL,ha⟩ := (hr.multiplicities hd e hp).matrices (hd.injective.comp hi)
  refine ⟨⟨U.map φ,L.map φ,?_,?_,?_⟩⟩
  · rw [← Matrix.map_mul,hU,Matrix.map_one φ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul,hL,Matrix.map_one φ (map_zero φ) (map_one φ)]
  · intro g
    have eq : (bettiAt K r g).map j = (bettiAt F r g).map φ := by
      ext i k
      change j ((r g i k : ℤ) : K) = φ ((r g i k : ℤ) : F)
      rw [map_intCast,map_intCast]
    rw [eq,← Matrix.map_mul,ha,Matrix.map_mul,Matrix.diagonal_map (map_zero φ)]
    simp only [Function.comp_apply,he]

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.CMPolarizingMultiplier
section



/-! # The sign of the polarizing multiplier over the maximal real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Primes Reduction Isobaric AtCoefficient
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace CMSign
variable {K K' F : Type u} [Field K] [Field K'] [NumberField K] [Algebra K K']
    [Field F] {n : ℕ} {J : FieldView K K'} {δ : finrank K K' = 2}
    {ε : GK K →* Fˣ} {a b : GK K} {τ τ' : K →+* ℂ}

def sign (J : FieldView K K') (δ : finrank K K' = 2) (F : Type u) [Field F] : GK K →* Fˣ :=
  (Units.map (Int.castRingHom F).toMonoidHom).comp (J.quadratic δ)

def multiplier (J : FieldView K K') (δ : finrank K K' = 2) (ε : GK K →* Fˣ) (n : ℕ) :
    GK K →* Fˣ :=
  MonoidHom.mk' (fun g ↦ ε g ^ (1-(n:ℤ)) * sign J δ F g ^ n) fun g h ↦ by
    dsimp only
    rw [map_mul,map_mul,mul_zpow,mul_pow,mul_mul_mul_comm]

theorem restricted (δ : finrank K K' = 2) (n : ℕ) (ε : GK K →* Fˣ) (g : GK K') :
    (multiplier J δ ε n (J.emb g)).val = Isobaric.power (ε.comp J.emb) (1-n) g := by
  have hh : J.emb g ∈ (J.quadratic δ).ker := by
    rw [FieldView.quadratic_kernel]
    exact ⟨g,rfl⟩
  have ht : sign J δ F (J.emb g) = 1 :=
    (congrArg (Units.map (Int.castRingHom F).toMonoidHom) (MonoidHom.mem_ker.mp hh)).trans
      (map_one _)
  change (ε (J.emb g) ^ (1-(n:ℤ)) * sign J δ F (J.emb g) ^ n).val = _
  rw [ht,one_pow,mul_one]
  rfl

def OddAtInfinity (ε : GK K →* Fˣ) : Prop :=
  ∀ {a : GK K} {τ : K →+* ℂ}, RealLift τ a → ε a = -1

theorem negative (n : ℕ) (hi : Nonreal K') (he : OddAtInfinity ε) (ha : RealLift τ a) :
    multiplier J δ ε n a = -1 := by
  have h : sign J δ F a = -1 := by
    apply Units.ext
    change ((J.quadratic δ a).val : F) = (-1 : Fˣ).val
    rw [FieldView.negative δ hi ha]
    simp
  change ε a ^ (1-(n:ℤ)) * sign J δ F a ^ n = _
  rw [h,he ha,← zpow_natCast,← zpow_add,sub_add_cancel,zpow_one]

theorem tate_odd {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p}
    [Algebra V.D F] (κ : ℤ_[p] →+* V.D) :
    OddAtInfinity (Tate.pass F (Tate.cyc K κ)) := by
  intro a τ h
  apply Units.ext
  change algebraMap V.D F (κ (epsilon K p a).val) = (-1 : Fˣ).val
  rw [h.cyclo p,map_neg,map_one,map_neg,map_one,Units.val_neg,Units.val_one]

end CMSign
end BUFM.PositiveBG

end
end


-- Positive.TransportPolarizingForm
section



/-! # Transporting an odd polarization between two complex conjugations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Primes Reduction Isobaric AtCoefficient
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace CMSign
variable {K K' F : Type u} [Field K] [Field K'] [NumberField K] [Algebra K K']
    [Field F] {n : ℕ} {J : FieldView K K'} {δ : finrank K K' = 2}
    {ε : GK K →* Fˣ} {a b : GK K} {τ τ' : K →+* ℂ}

/-- The bilinear form at a single real place, with its sign determined
by the multiplier. -/
structure Pairing (J : FieldView K K') (a : GK K) (μ : GK K →* Fˣ)
    (r : GK K' →* Matrix (Fin n) (Fin n) F) where
  B : LinearMap.BilinForm F (Fin n → F)
  perfect : B.Nondegenerate
  symmetry : ∀ x y, B x y = -(μ a).val * B y x
  equivariant : ∀ (g h : GK K'), J.emb h = a * J.emb g * a → ∀ x y,
    B (r g *ᵥ x) (r h *ᵥ y) = (μ (J.emb g)).val * B x y

variable {r : GK K' →* Matrix (Fin n) (Fin n) F} {μ : GK K →* Fˣ}

omit [NumberField K] in
theorem Pairing.transport (D : Pairing J a μ r) (ha : a*a = 1) (hb : b*b = 1)
    (ea : μ a = -1) (eb : μ b = -1) (t : GK K') (ht : J.emb t = a*b) :
    Nonempty (Pairing J b μ r) := by
  let C := D.B.comp LinearMap.id (r t).mulVecLin
  have hc (x y) : C x y = D.B x (r t *ᵥ y) := rfl
  refine ⟨⟨C,?_,?_,?_⟩⟩
  · intro x hx
    apply D.perfect
    intro y
    have hy := hx (r t⁻¹ *ᵥ y)
    rwa [hc,mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,one_mulVec] at hy
  · intro x y
    have he : J.emb t⁻¹ = a * J.emb t * a := by
      rw [map_inv,ht,_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right ha,
        inv_eq_of_mul_eq_one_right hb,← mul_assoc,ha,one_mul]
    have h := D.equivariant t t⁻¹ he y (r t *ᵥ x)
    rw [mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec,ht,map_mul,ea,eb] at h
    rw [hc,hc,D.symmetry,ea,eb]
    simpa only [Units.val_mul,Units.val_neg,Units.val_one,neg_mul_neg,neg_neg,one_mul] using h
  · intro g k hk x y
    have e : J.emb (t*k*t⁻¹) = a*J.emb g*a := by
      rw [map_mul,map_mul,map_inv,ht,hk,_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right ha,
        inv_eq_of_mul_eq_one_right hb]
      rw [← mul_assoc (a*b) (b*J.emb g) b,← mul_assoc (a*b) b, mul_assoc a b b,hb,mul_one,
        mul_assoc _ b, ← mul_assoc b b,hb,one_mul]
    have h := D.equivariant g _ e x (r t *ᵥ y)
    rw [mulVec_mulVec,← map_mul,inv_mul_cancel_right] at h
    rw [hc,hc,mulVec_mulVec,← map_mul]
    exact h

end CMSign
end BUFM.PositiveBG

end
end


-- Positive.SymmetricAtAnyRealPlace
section


/-! # The symmetric conjugate-dual pairing at a prescribed infinite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Primes Reduction Isobaric AtCoefficient
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace CMSign
variable {K K' F : Type u} [Field K] [Field K'] [NumberField K] [Algebra K K']
    [Field F] {n : ℕ} {J : FieldView K K'} {δ : finrank K K' = 2}
    {ε : GK K →* Fˣ} {a b : GK K} {τ τ' : K →+* ℂ}

variable {r : GK K' →* Matrix (Fin n) (Fin n) F}

theorem at_infinity (hn : Nonreal K') (he : OddAtInfinity ε)
    (ha : RealLift τ a) (hb : RealLift τ' b)
    (D : Pairing J a (multiplier J δ ε n) r) :
    Nonempty (Pairing J b (multiplier J δ ε n) r) := by
  have ht : a*b ∈ (J.quadratic δ).ker := by
    rw [MonoidHom.mem_ker,map_mul,FieldView.negative δ hn ha,FieldView.negative δ hn hb]
    simp
  rw [FieldView.quadratic_kernel] at ht
  obtain ⟨t,ht⟩ := ht
  exact D.transport ha.square hb.square (negative n hn he ha) (negative n hn he hb) t ht

theorem symmetric (hn : Nonreal K') (he : OddAtInfinity ε)
    (ha : RealLift τ a) (hb : RealLift τ' b)
    (D : Pairing J a (multiplier J δ ε n) r)
    (σ : GK K' →* GK K') (hs : ∀ g, J.emb (σ g) = b*J.emb g*b) :
    Nonempty (SymmetricPolarization σ (power (ε.comp J.emb) (1-n)) r) := by
  obtain ⟨D'⟩ := at_infinity hn he ha hb D
  refine ⟨⟨D'.B,D'.perfect,?_,?_⟩⟩
  · intro x y
    have h := D'.symmetry x y
    rwa [negative n hn he hb,Units.val_neg,Units.val_one,neg_neg,one_mul] at h
  · intro g x y
    rw [D'.equivariant g _ (hs g),restricted]

end CMSign
end BUFM.PositiveBG

end
end


-- Positive.ChangingTheRealizationOfAPolarizedRepresentation
section


/-! # Pulling a conjugate pairing back along an arbitrary representation isomorphism -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Primes Reduction Isobaric AtCoefficient
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace CMSign
variable {K K' F : Type u} [Field K] [Field K'] [NumberField K] [Algebra K K']
    [Field F] {n : ℕ} {J : FieldView K K'} {δ : finrank K K' = 2}
    {ε : GK K →* Fˣ} {a b : GK K} {τ τ' : K →+* ℂ}


variable {r s : GK K' →* Matrix (Fin n) (Fin n) F} {μ : GK K →* Fˣ}

omit [NumberField K] in
theorem Pairing.pull (D : Pairing J a μ s) (U : GL (Fin n) F)
    (h : ∀ g, U.val * r g = s g * U.val) : Nonempty (Pairing J a μ r) := by
  let C := D.B.comp U.val.mulVecLin U.val.mulVecLin
  have hc (x y) : C x y = D.B (U.val *ᵥ x) (U.val *ᵥ y) := rfl
  refine ⟨⟨C,?_,?_,?_⟩⟩
  · intro x hx
    apply Matrix.mulVec_injective_of_isUnit U.isUnit
    rw [mulVec_zero]
    apply D.perfect
    intro y
    have hy := hx (U.inv *ᵥ y)
    rwa [hc,mulVec_mulVec,U.val_inv,one_mulVec] at hy
  · intro x y
    exact D.symmetry _ _
  · intro g k he x y
    rw [hc,hc,mulVec_mulVec,mulVec_mulVec,h,h,← mulVec_mulVec,← mulVec_mulVec]
    exact D.equivariant g k he _ _

end CMSign
end BUFM.PositiveBG

end
end


-- Positive.PowersOfBlocks
section



/-! # Restriction to a sum of conjugate Satake parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace TracePairing

theorem traces_across_sizes {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    {R : Matrix α α ℂ} {S : Matrix β β ℂ} (h : R.charpoly = S.charpoly) (k : ℕ) :
    (R ^ k).trace = (S ^ k).trace := by
  have hn : Fintype.card β = Fintype.card α := by
    rw [← charpoly_natDegree_eq_dim R,← charpoly_natDegree_eq_dim S,h]
  let e : β ≃ α := Fintype.equivOfCardEq hn
  have he : R.charpoly = (reindexAlgEquiv ℂ ℂ e S).charpoly := by
    rw [reindexAlgEquiv_apply,charpoly_reindex,h]
  rw [powers_of_characteristic he,← map_pow,reindexAlgEquiv_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

theorem traces_of_blocks {G : Type u} [Fintype G] [DecidableEq G] {n : ℕ}
    (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℂ} {r : G → ℕ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (h : R.charpoly = (blockDiagonal' T).charpoly) (k : ℕ) :
    (R ^ k).trace = ∑ i, (T i ^ k).trace := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [traces_across_sizes h,← blockDiagonal'_pow,trace_blockDiagonal']
  rfl

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.RelativeSatakeComparison
section




/-! # Two characteristic polynomials for a weak cyclic lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

/-- A self-twist at the lower prime and the weak lifting identity
at the first prime above it. Both are in the fixed final-rank
normalization. Each term in the direct sum is counted once. -/
def AtReturn (t : X → GK K) (d : U →* P)
    (A : Values Y.forms (W.comap q)) (B : Values Y.forms (U.comap q))
    (χ : d.range →* ℂˣ) (z : Frobenius K) :=
  ∀ (f : ℕ) (hf : FirstReturn q z.φ⁻¹ U f)
    (n : ℕ) (_ : 0 < n) (R : GL (Fin n) ℂ), Y.AtPower z f B R.val →
    let c := relative d hf
    R.val.charpoly = ((χ c).val • R.val).charpoly ∧
    ∀ [Fintype d.range] (s : d.range → U), Function.RightInverse s d.rangeRestrict →
      ∀ (r : d.range → ℕ) (_ : ∀ i, 0 < r i) (T : ∀ i, GL (Fin (r i)) ℂ),
        (∀ i, Y.AtPower (z.moved (t (s i).val)⁻¹) (f*orderOf c) A (T i).val) →
          (R.val ^ orderOf c).charpoly = (blockDiagonal' (fun i ↦ (T i).val)).charpoly

def WeakLift (t : X → GK K) (d : U →* P)
    (A : Values Y.forms (W.comap q)) (B : Values Y.forms (U.comap q)) :=
  ∃ χ : d.range →* ℂˣ, Function.Injective χ ∧
    AtGood (Y.AtReturn t d A B χ)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NonreturningTraces
section


/-! # Vanishing forced by the character of the relative extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

omit [NumberField K] [Fintype X] [IsCyclic X] in
theorem nonreturning (hW : W = d.ker.map U.subtype) (hi : Function.Injective χ)
    (hf : FirstReturn q z.φ⁻¹ U f) {n₀ : ℕ} (hn : 0 < n₀)
    {R : GL (Fin n₀) ℂ} (hr : Y.AtPower z f B R.val)
    (ht : R.val.charpoly = ((χ (relative d hf)).val • R.val).charpoly)
    (m : ℕ) (hm : 0 < m) (hw : z.φ⁻¹^(f*m) ∉ W.comap q) : B.atPrime z (f*m) = 0 := by
  letI : Nonempty (Fin n₀) := ⟨⟨0,hn⟩⟩
  have h := TracePairing.powers_of_characteristic ht m
  rw [TracePairing.scalar_trace] at h
  have hx : (χ (relative d hf)).val ^ m ≠ 1 := by
    intro he
    apply hw
    apply (upper_iff hW hf _).mpr
    apply hi
    rw [map_pow,map_one]
    exact Units.ext he
  apply Y.complex.injective
  rw [hr m hm,map_zero]
  exact (mul_eq_zero.mp (by
    rw [sub_mul,one_mul,← h,sub_self] :
      ((χ (relative d hf)).val ^ m - 1) * (R.val ^ m).trace = 0)).resolve_left
        (sub_ne_zero.mpr hx)

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReturningBlockTraces
section


/-! # Traces after a first upper return -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

omit [NumberField K] [Fintype X] [IsCyclic X] in
theorem at_block_return [Fintype d.range] {n₀ k : ℕ} (hn : 0 < n₀)
    {R : GL (Fin n₀) ℂ} (hr : Y.AtPower z f B R.val)
    (s : d.range → U) (r : d.range → ℕ) (T : ∀ i, GL (Fin (r i)) ℂ)
    (hv : ∀ i, Y.AtPower (z.moved (t (s i).val)⁻¹) (f*k) A (T i).val)
    (hc : (R.val ^ k).charpoly = (blockDiagonal' (fun i ↦ (T i).val)).charpoly)
    (m : ℕ) (hm : 0 < m) (hk : k ∣ m) :
    ∑ i, A.atPrime (z.moved (t (s i).val)⁻¹) (f*m) = B.atPrime z (f*m) := by
  obtain ⟨j,rfl⟩ := hk
  have hj : 0 < j := Nat.pos_of_mul_pos_left hm
  apply Y.complex.injective
  rw [map_sum,hr _ hm,pow_mul,TracePairing.traces_of_blocks hn hc,← Nat.mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ hv i j hj

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeakLiftTransfer
section



/-! # Cyclic transfer at every Frobenius power from weak lifting -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : GK K →* X} {t : X → GK K}
    {A : Values Y.forms (W.comap q)} {B : Values Y.forms (U.comap q)}
    {z : Frobenius K} {f : ℕ} {χ : d.range →* ℂˣ}
set_option maxHeartbeats 3500000

omit [NumberField K] in
theorem weak_transfer (ha : Y.HasMatrices A) (hb : Y.HasMatrices B)
    (hW : W = d.ker.map U.subtype) (h : Y.WeakLift t d A B) :
    Transfers q t W d A.atPrime B.atPrime := by
  obtain ⟨χ,hi,hc⟩ := h
  obtain ⟨D,hD,hd⟩ := (AtGood.pair hb hc).pair ha
  refine ⟨D,hD,fun z hz m hm hu ↦ ?_⟩
  obtain ⟨f,hf⟩ := first_return q z.φ⁻¹ U
  obtain ⟨n₀,hn,R,hr⟩ := (hd z hz).1.1 f hf.1 hf.2.1
  obtain ⟨ht,hb'⟩ := (hd z hz).1.2 f hf n₀ hn R hr
  obtain ⟨j,rfl⟩ := hf.2.2 m hu
  have hj : 0 < j := Nat.pos_of_mul_pos_left hm
  refine ⟨Y.nonreturning hW hi hf hn hr ht j hj,?_⟩
  intro hw _ s hs
  let k := orderOf (relative d hf)
  have hk : k ∣ j := orderOf_dvd_iff_pow_eq_one.mpr ((upper_iff hW hf j).mp hw)
  have hall (i : d.range) :=
    (hd (z.moved (t (s i).val)⁻¹) hz).2 (f*k) (Nat.mul_pos hf.1 (orderOf_pos _))
      (moved_return z hf hW (t (s i).val)⁻¹)
  choose r hpos T hT using hall
  exact Y.at_block_return hn hr s r T hT (hb' s hs r hpos T hT) j hj hk

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.DegreeFromPositiveTraces
section


/-! # Positive traces determine the rank of an invertible parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace TracePairing
open Polynomial
variable {n m : ℕ} {R : GL (Fin n) ℂ} {S : GL (Fin m) ℂ}

theorem at_zero_ne (R : GL (Fin n) ℂ) : R.val.charpoly.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]
  intro h
  have he : R.val.det ≠ 0 := (GeneralLinearGroup.det R).ne_zero
  exact he (by rw [det_eq_sign_charpoly_coeff,h,mul_zero])

theorem positive_rank (h : ∀ r : ℕ, 0 < r → (R.val ^ r).trace = (S.val ^ r).trace) :
    n = m := by
  have hp (p : ℂ[X]) :
      (aeval R.val p).trace - (aeval S.val p).trace = p.eval 0 * ((n:ℂ) - m) := by
    induction p using Polynomial.induction_on' with
    | add p q ha hb =>
      rw [map_add,map_add,trace_add,trace_add,eval_add,add_mul,← ha,← hb]
      ring
    | monomial j a =>
      rw [aeval_monomial,aeval_monomial,← Algebra.smul_def,← Algebra.smul_def,
        trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,eval_monomial]
      by_cases hj : j = 0
      · simp only [hj,pow_zero,trace_one,Fintype.card_fin,mul_one,mul_sub]
      · rw [h j (Nat.pos_of_ne_zero hj),sub_self,zero_pow hj,mul_zero,zero_mul]
  specialize hp (R.val.charpoly * S.val.charpoly)
  rw [aeval_mul,aeval_mul,aeval_self_charpoly,aeval_self_charpoly,zero_mul,mul_zero,
    trace_zero,trace_zero,sub_self,eval_mul] at hp
  exact Nat.cast_injective (R:=ℂ) (sub_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left
    (mul_ne_zero (at_zero_ne R) (at_zero_ne S))))

end TracePairing
end BUFM.PositiveBG

end
end
