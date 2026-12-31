import CoreBatch10536
import CoreBatch00243
import CoreBatch00231
import CoreBatch10366
import CoreBatch10297
import CoreBatch00229
import CoreBatch00227
import CoreBatch10330
import CoreBatch00201
import CoreBatch10333
import CoreBatch00752
import CoreBatch00202


-- SGAction
section


/-! # The sign cocycle on the conjugate coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}

open Matrix
namespace Signs
variable {i : ι} (D : Signs H i) {k : Type u} [Field k]


def idx (g : GK F) (j : ι) : ι := (D.stable g j).choose

theorem idx_sq (g : GK F) (j : ι) :
    actOn g (D.y j ^ 2) = D.y (D.idx g j) ^ 2 :=
  (D.stable g j).choose_spec

theorem idx_mul (g h : GK F) (j : ι) : D.idx (g*h) j = D.idx g (D.idx h j) := by
  apply D.inj
  change _ ^ 2 = _ ^ 2
  rw [← D.idx_sq,← D.idx_sq,← D.idx_sq]; rfl

theorem idx_one (j : ι) : D.idx 1 j = j :=
  D.inj (D.idx_sq 1 j).symm

theorem idx_inj (g : GK F) : Injective (D.idx g) := by
  intro a b e
  have h := congrArg (D.idx g⁻¹) e
  rwa [← D.idx_mul,← D.idx_mul,inv_mul_cancel,D.idx_one,D.idx_one] at h

theorem plus_minus (g : GK F) (j : ι) :
    actOn g (D.y j) = D.y (D.idx g j) ∨ actOn g (D.y j) = -D.y (D.idx g j) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow _ _ _).symm.trans (D.idx_sq g j))


variable (k) in
def entry (g : GK F) (j : ι) : k :=
  if actOn g (D.y j) = D.y (D.idx g j) then 1 else -1

theorem pos {g : GK F} {j : ι} (h : actOn g (D.y j) = D.y (D.idx g j)) :
    D.entry k g j = 1 := if_pos h

theorem neg {g : GK F} {j : ι} (h : actOn g (D.y j) = -D.y (D.idx g j)) :
    D.entry k g j = -1 := by
  apply if_neg
  intro e
  apply D.ne (D.idx g j)
  have e' : (2 : AlgebraicClosure F)*D.y (D.idx g j) = 0 := by
    rw [two_mul,← neg_eq_iff_add_eq_zero]; exact h.symm.trans e
  exact (mul_eq_zero.mp e').resolve_left (by norm_num)

theorem entry_one (j : ι) : D.entry k 1 j = 1 :=
  D.pos (by rw [D.idx_one];rfl)

theorem entry_unit (g : GK F) (j : ι) : D.entry k g j * D.entry k g j = 1 := by
  unfold entry; split <;> simp

theorem entry_mul (g h : GK F) (j : ι) :
    D.entry k (g*h) j = D.entry k g (D.idx h j) * D.entry k h j := by
  have eq : actOn (g*h) (D.y j) = actOn g (actOn h (D.y j)) := rfl
  rcases D.plus_minus h j with ah|ah <;> rcases D.plus_minus g (D.idx h j) with ag|ag
  · rw [D.pos ah,D.pos ag,one_mul]
    apply D.pos; rw [eq,ah,ag,D.idx_mul]
  · rw [D.pos ah,D.neg ag,mul_one]
    apply D.neg; rw [eq,ah,ag,D.idx_mul]
  · rw [D.neg ah,D.pos ag,one_mul]
    apply D.neg; rw [eq,ah,map_neg,ag,D.idx_mul]
  · rw [D.neg ah,D.neg ag,neg_mul_neg,one_mul]
    apply D.pos; rw [eq,ah,map_neg,ag,neg_neg,D.idx_mul]

end Signs


end BUFM.SignedAux
end

end


-- SGMatrices
section



/-! # A signed permutation representation and its invariant form -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}

open Matrix
namespace Signs
variable {i : ι} (D : Signs H i) {k : Type u} [Field k]
variable [DecidableEq ι]


variable (k) in
def block (g : GK F) : Matrix ι ι k :=
  Matrix.of fun r j ↦ if D.idx g j = r then D.entry k g j else 0

theorem block_one : D.block k 1 = 1 := by
  ext r j
  simp [block,D.idx_one,D.entry_one,Matrix.one_apply,eq_comm]

theorem block_mul (g h : GK F) : D.block k (g*h) = D.block k g * D.block k h := by
  ext r j
  rw [Matrix.mul_apply,Finset.sum_eq_single (D.idx h j)]
  · simp [block,D.idx_mul,D.entry_mul,ite_mul]
  · intro s _ hs
    simp [block,Ne.symm hs]
  · simp

theorem block_transpose (g : GK F) : (D.block k g)ᵀ = D.block k g⁻¹ := by
  ext r j
  have h : D.idx g⁻¹ j = r ↔ D.idx g r = j := by
    rw [← (D.idx_inj g).eq_iff,← D.idx_mul,mul_inv_cancel,D.idx_one,eq_comm]
  simp only [Matrix.transpose_apply,block,Matrix.of_apply,h]
  split
  next e =>
    rw [← e]
    have he := D.entry_mul (k:=k) g⁻¹ g r
    rw [inv_mul_cancel,D.entry_one] at he
    exact mul_right_cancel₀ (show D.entry k g r ≠ 0 from
      fun h ↦ one_ne_zero (by rw [he,h,mul_zero])) ((D.entry_unit g r).trans he)
  rfl

variable (k) in
def rho : GK F →* GL ι k where
  toFun g := ⟨D.block k g,D.block k g⁻¹,
    by rw [← D.block_mul,mul_inv_cancel,D.block_one],
    by rw [← D.block_mul,inv_mul_cancel,D.block_one]⟩
  map_one' := Units.ext D.block_one
  map_mul' g h := Units.ext (D.block_mul g h)

theorem rho_val (g : GK F) : (D.rho k g).val = D.block k g := rfl

theorem form (g : GK F) : (D.rho k g).val * (D.rho k g).valᵀ = 1 := by
  rw [D.rho_val,D.block_transpose,← D.block_mul,mul_inv_cancel,D.block_one]

theorem action {L : Type v} [Field L] (f : k →+* L) (g : GK F) (x : ι → L) (j : ι) :
    (f.mapMatrix (D.rho k g).val *ᵥ x) (D.idx g j) = f (D.entry k g j) * x j := by
  rw [D.rho_val,Matrix.mulVec,dotProduct,Finset.sum_eq_single j]
  · simp [block]
  · intro l _ hl
    simp [block,show D.idx g l ≠ D.idx g j from (D.idx_inj g).ne hl]
  · simp

end Signs


end BUFM.SignedAux
end

end


-- SGDistinct
section


/-! # Local constancy and separation on the diagonal -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}

open Matrix
namespace Signs
variable {i : ι} (D : Signs H i) {k : Type u} [Field k]
variable [DecidableEq ι]


theorem idx_fixed (g : GK F) (e : ∀ l, actOn g (D.y l ^ 2) = D.y l ^ 2) (j : ι) :
    D.idx g j = j := D.inj ((D.idx_sq g j).symm.trans (e j))

theorem smooth : IsLocallyConstant (D.rho k) := by
  haveI := top_group (K:=F)
  obtain ⟨B,hb,_,_,hs⟩ := layerFor (H:=⊤) (by simp) _ (Set.finite_range D.y)
  apply Marked.lc_of_open
  refine Subgroup.isOpen_mono (H₁:=B.fixingSubgroup) ?_ (fixingSubgroup_isOpen _)
  intro g hg
  have he (j : ι) : actOn g (D.y j) = D.y j :=
    (mem_fixingSubgroup_iff B g).mp hg _ (hs (Set.mem_range_self _))
  have e (j : ι) : D.idx g j = j :=
    D.idx_fixed _ (fun l ↦ by rw [map_pow,he]) j
  have hp (j : ι) : D.entry k g j = 1 := D.pos (by rw [e,he])
  apply Units.ext
  change D.block k g = (1 : Matrix ι ι k)
  ext r j
  simp [block,e,hp,Matrix.one_apply,eq_comm]

theorem nonzero (g : GK F) (j : ι) : D.entry k g j ≠ 0 :=
  fun e ↦ one_ne_zero ((D.entry_unit g j).symm.trans (by rw [e,mul_zero]))

theorem diagonal_test (h₂ : (2:k) ≠ 0) {j : ι} (hj : j ≠ i) :
    ∃ g ∈ H, (∀ l, D.idx g l = l) ∧ D.entry k g i ≠ D.entry k g j := by
  obtain ⟨g,hg,he,hn⟩ := D.flip j hj
  have h := D.idx_fixed g he
  have hw : (1:k) ≠ -1 := by
    intro e
    exact h₂ (by rw [← one_add_one_eq_two,← eq_neg_iff_add_eq_zero];exact e)
  refine ⟨g,hg,h,?_⟩
  rcases D.plus_minus g i with e|e <;> rcases D.plus_minus g j with f|f
  · exact (hn (by rw [map_mul,e,f,h,h])).elim
  · rw [D.pos e,D.neg f]; exact hw
  · rw [D.neg e,D.pos f]; exact hw.symm
  exact (hn (by rw [map_mul,e,f,h,h,neg_mul_neg])).elim

theorem transitive (j l : ι) : ∃ g ∈ H, D.idx g j = l := by
  obtain ⟨g,hg,he⟩ := D.move j l
  exact ⟨g,hg,D.inj ((D.idx_sq g j).symm.trans he)⟩

end Signs


end BUFM.SignedAux
end

end


-- SGExtract
section


/-! # Extraction of a coordinate from an invariant subspace -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}

open Matrix
namespace Signs
variable {i : ι} (D : Signs H i) {k : Type u} [Field k]
variable [DecidableEq ι]

variable {L : Type v} [Field L] {f : k →+* L} {W : Submodule L (ι → L)}


def Keeps (f : k →+* L) (W : Submodule L (ι → L)) : Prop :=
  ∀ g ∈ H, ∀ x ∈ W, f.mapMatrix (D.rho k g).val *ᵥ x ∈ W

theorem extract (h₂ : (2:k) ≠ 0) (hw : D.Keeps f W) (hne : W ≠ ⊥)
    (s : Finset ι) (hs : i ∉ s) :
    ∃ x ∈ W, x i ≠ 0 ∧ ∀ j ∈ s, x j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx'
    obtain ⟨g,hg,he⟩ := D.transitive j i
    refine ⟨_,hw _ hg _ hx,?_,by simp⟩
    have h := D.action f g x j
    rw [he] at h
    rw [h]
    exact mul_ne_zero ((map_ne_zero f).mpr (D.nonzero g j)) hj

  | @insert j s hj ih =>
    have hji : j ≠ i := fun e ↦ hs (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨x,hx,xi,xs⟩ := ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
    obtain ⟨g,hg,hd,hn⟩ := D.diagonal_test h₂ hji
    let y := f.mapMatrix (D.rho k g).val *ᵥ x - f (D.entry k g j) • x
    have he (l : ι) : y l = (f (D.entry k g l) - f (D.entry k g j)) * x l := by
      have h := D.action f g x l
      rw [hd] at h
      rw [sub_mul,← h]
      rfl
    refine ⟨y,W.sub_mem (hw _ hg _ hx) (W.smul_mem _ hx),?_,?_⟩
    · rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr (f.injective.ne hn)) xi
    intro l hl
    rw [he]
    rcases Finset.mem_insert.mp hl with h|h
    · simp [h]
    simp [xs l h]

end Signs


end BUFM.SignedAux
end

end


-- SGSimple
section


/-! # Absolute simplicity over the prescribed open subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
variable {ι : Type u} [Fintype ι]
    {H : Subgroup (GK F)}

open Matrix
namespace Signs
variable {i : ι} (D : Signs H i) {k : Type u} [Field k]
variable [DecidableEq ι]

variable {L : Type v} [Field L] {f : k →+* L} {W : Submodule L (ι → L)}


theorem simple (h₂ : (2:k) ≠ 0) (f : k →+* L) :
    Dwork.Binary.SimpleAt f ((D.rho k).comp H.subtype) := by
  intro W hw
  by_cases he : W = ⊥
  · exact .inl he
  right
  have hW : D.Keeps f W := fun g hg ↦ hw (⟨g,hg⟩ : H)
  obtain ⟨x,hx,xi,xs⟩ := D.extract h₂ hW he (Finset.univ.erase i) (by simp)
  have units (j : ι) : (Pi.single j 1 : ι → L) ∈ W := by
    obtain ⟨g,hg,eq⟩ := D.transitive i j
    let y := f.mapMatrix (D.rho k g).val *ᵥ x
    have heq (t : ι) : y (D.idx g t) = f (D.entry k g t) * x t := D.action _ _ _ _
    have yj : y j ≠ 0 := by
      rw [← eq,heq]
      exact mul_ne_zero ((map_ne_zero f).mpr (D.nonzero g i)) xi
    have hy : (y j)⁻¹ • y = Pi.single j 1 := by
      ext t
      rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      by_cases h : t = j
      · rw [h,if_pos rfl,inv_mul_cancel₀ yj]
      rw [if_neg h]
      obtain ⟨l,rfl⟩ := Finite.surjective_of_injective (D.idx_inj g) t
      have hn : l ≠ i := fun e ↦ h (by rw [e,eq])
      rw [heq,xs l (by simp [hn]),mul_zero,mul_zero]
    rw [← hy]
    exact W.smul_mem _ (hW g hg _ hx)

  rw [Submodule.eq_top_iff']
  intro v
  have hh : v = ∑ j : ι, v j • (Pi.single j 1 : ι → L) := by
    ext r
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hh]
  exact W.sum_mem fun j _ ↦ W.smul_mem _ (units j)

end Signs


end BUFM.SignedAux
end

end


-- SGIndex
section





/-! # A nontrivial cyclotomic character below the index threshold -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
open Dwork.Binary Matrix Module
variable {N K : Type u} [Field N] [NumberField N] [Algebra F N]
    [Field K] [NumberField K] [Algebra N K] {p : ℕ} [Fact p.Prime]
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k]


theorem bar_moved (V : FieldView F N) (hF : finrank ℚ F = 1)
    (hd : finrank F N + 1 < p) : ∃ g, epsBar N p g ≠ 1 := by
  have hs : Surjective (epsilon F p) := by
    intro x
    obtain ⟨v,hv,_⟩ := FieldView.place_over F p
    obtain ⟨w,hw⟩ := prime_above v
    obtain ⟨g,_,hg⟩ := Rational.rational_inertia F hF p v hv w hw x
    exact ⟨g,hg⟩
  have hq := QuotientGroup.quotientKerEquivOfSurjective (epsBar F p)
    (PositiveBG.SinglePlace.Induction.onto_bar hs)
  have he : (epsBar F p).ker.index = p-1 := by
    change Nat.card (GK F ⧸ (epsBar F p).ker) = _
    rw [Nat.card_congr hq.toEquiv, pow_one, Nat.card_eq_fintype_card, ZMod.card_units]
  by_contra! h
  have hr : V.emb.range ≤ (epsBar F p).ker := by
    rintro _ ⟨g,rfl⟩
    rw [MonoidHom.mem_ker,epsBar_view,h]
  have hx := Subgroup.index_dvd_of_le hr
  rw [V.index,he] at hx
  have := Nat.le_of_dvd (Module.finrank_pos (R := F) (M := N)) hx
  omega

theorem bar_open (p : ℕ) [Fact p.Prime] (V : FieldView F N) :
    IsOpen (((epsBar N p).ker.map V.emb : Subgroup (GK F)) : Set (GK F)) := by
  have ho : IsLocallyConstant (epsBar N p) := PositiveBG.SinglePlace.Induction.local_bar
  exact V.open_embedding.isOpenMap _ (ho.isOpen_fiber 1)


end BUFM.SignedAux
end

end


-- SGPreserve
section


/-! # Simultaneous preservation of the root exclusion and absolute simplicity -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SignedAux
universe u v w
open scoped BigOperators Classical
open Function
open NumberField Reduction Primes
open Primes.IntegralLevels Primes.GaloisModel
open IntermediateField InfiniteGalois
open scoped NumberField
variable {F : Type u} [Field F] [NumberField F] {E : Layer F} [FiniteDimensional F E]
open Dwork.Binary Matrix Module
variable {N K : Type u} [Field N] [NumberField N] [Algebra F N]
    [Field K] [NumberField K] [Algebra N K] {p : ℕ} [Fact p.Prime]
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k]


structure Conditions (p : ℕ) [Fact p.Prime] (U : GK K →* GL ι k) : Prop where
  excludes : ∀ ζ : K, ¬ IsPrimitiveRoot ζ p
  simple : ∀ {L : Type u} [Field L] (f : k →+* L),
    SimpleAt f (U.comp (epsBar K p).ker.subtype)

def Orthogonal {G : Type v} [Group G] (U : G →* GL ι k) : Prop :=
  ∀ g, (U g).val * (U g).valᵀ = 1

theorem acquire (V : FieldView F N) (hF : finrank ℚ F = 1)
    (hd : finrank F N + 1 < p) (c : InfiniteFrobenius F) (i : ι) (h₂ : (2:k) ≠ 0) :
    ∃ U : GK F →* GL ι k, IsLocallyConstant U ∧ Orthogonal U ∧
    ∃ A : IntermediateField N (AlgebraicClosure N), FiniteDimensional N A ∧ IsGalois N A ∧
      ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ A = ⊥ → Conditions p ((U.comp V.emb).comp Z.emb) := by
  let H := (epsBar N p).ker.map V.emb
  obtain ⟨d⟩ := signs c (bar_open p V) i
  let U := d.rho k
  have hc : IsLocallyConstant U := d.smooth
  obtain ⟨A,ha,hg,hs⟩ := Avoidance.finite_avoidance p (f := U.comp V.emb)
    (hc.comp_continuous V.continuous)
  refine ⟨U,hc,d.form,A,ha,hg,?_⟩
  intro K _ _ _ Z hv
  have hr := hs K Z hv
  have hr' (g : GK N) : ∃ x : GK K,
      U (V.emb (Z.emb x)) = U (V.emb g) ∧ epsBar K p x = epsBar N p g := by
    obtain ⟨x,hx,he⟩ := hr g
    refine ⟨x,hx,?_⟩
    rw [epsBar,epsBar,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  constructor
  · obtain ⟨g,hg'⟩ := bar_moved V hF hd
    obtain ⟨x,_,he⟩ := hr' g
    exact excludes_root (g := x) (he ▸ hg' : epsBar K p x ≠ 1)
  intro L _ f W hw
  apply d.simple h₂ f W
  rintro ⟨_,g,hg',rfl⟩ y hy
  obtain ⟨x,hx,he⟩ := hr' g
  have hm : x ∈ (epsBar K p).ker := MonoidHom.mem_ker.mpr (he.trans hg')
  change f.mapMatrix (U (V.emb g)).val *ᵥ y ∈ W
  rw [← hx]
  exact hw ⟨x,hm⟩ y hy


end BUFM.SignedAux
end

end


-- SGTarget
section



/-! # The orthogonal target in the coordinates of the comparison fibre -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

open Matching CompactSupport
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {G : Type w} [Group G]

variable [Finite k] [TopologicalSpace G]
structure SignedTarget (e : Fin (n+1) ≃ ι) (δ : G →* ℤ)
    (U : G →* GL ι k) (hn : n < Nat.card k) where
  S : System δ ι k
  J : GL ι k
  symmetric : J.valᵀ = J.val
  positive : ∀ g, δ g = 1 → S.mat g = U g
  form : ∀ g, δ g = 1 → (S.mat g).val * J.val * (S.mat g).valᵀ = (S.ν g).val • J.val
  lc : IsLocallyConstant δ → IsLocallyConstant U → IsLocallyConstant S.mat


theorem signed_target (e : Fin (n+1) ≃ ι) (δ : G →* ℤ)
    (U : G →* GL ι k) (hn : n < Nat.card k) (h : SignedAux.Orthogonal U) :
    Nonempty (SignedTarget e δ U hn) := by
  have hB : (1 : GL ι k).valᵀ = (1 : GL ι k).val := by simp
  have hd (g : G) : (U g).val * (1 : GL ι k).val * (U g).valᵀ =
      ((1 : G →* kˣ) g).val • (1 : GL ι k).val := by simp [h g]
  let S := numbered δ (1 : G →* kˣ) U 1 hB hd
  have ha (g : G) (hg : δ g = 1) : S.mat g = U g := by simp [S,numbered,hg]
  refine ⟨⟨S,1,hB,ha,fun g hg ↦ ?_,fun hδ hU ↦ ?_⟩⟩
  · rw [ha g hg]; exact hd g
  exact (hδ.prodMk hU).comp fun z ↦ if z.1 = 1 then z.2 else z.2 * 1

open Reduction Primes
variable {K : Type u} [Field K] [Fact p.Prime]
universe z
variable {Γ : Type z} [Group Γ] [TopologicalSpace Γ] {δ : Γ →* ℤ}
    {e : Fin (n+1) ≃ ι} {D : System δ ι k} {j : GK K →* Γ} {c : Γ}

theorem SignedTarget.cyclotomic {B : Type u} [Field B]
    (f : k →+* B) {hn : n < Nat.card k} {U : Γ →* GL ι k} (T : SignedTarget e δ U hn)
    (d : Lift D T.S j c) (h : ∀ g, δ (j g) = 1) (hs : SignedAux.Conditions p (U.comp j)) :
    SimpleAt f (D.mat ∘ (j.comp (epsBar K p).ker.subtype)) := by
  let a := (epsBar K p).ker.subtype
  have hm := d.restrict a continuous_subtype_val
  refine simple_congr (S := T.S.mat ∘ (j.comp a)) hm.P hm.τ hm.matchG ?_
  have ht : T.S.mat ∘ (j.comp a) = ⇑((U.comp j).comp a) :=
    funext fun g ↦ T.positive _ (h g.val)
  rw [ht]
  exact hs.simple f

end BUFM.Dwork.Binary

end
end


-- SGTargetDeterminants
section




/-! # Descent of the first determinant and the orthogonal similitude -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable {F : Type u} [Field F] {G : Type w} {f : G → Γ} {D : Numbers}
    {s n : ℕ} {e : Fin (n+1) ≃ ι} {U₀ : Γ →* GL ι L}

theorem signedTargets [Finite F] [Finite L] [TopologicalSpace Γ]
    (T : System δ ι k) (M : System δ ι k) (N : System δ ι L)
    {hn : n < Nat.card L} (E : Binary.SignedTarget e δ U₀ hn)
    (hs : Nat.card F = 2^s) (hp : 0 < s) (j : F →+* k)
    (hc : D.n*(2^s-1) ∣ 2^D.d-1) (hk : Nat.card k = 2^(2*D.d))
    (hd : ∀ g, δ g = 1 → ∃ m, (T.mat g).val = j.mapMatrix m)
    (hf : ∀ t, δ (f t) = 1) :
    Nonempty (Targets ⟨M,T,N,E.S⟩ D f s) := by
  refine ⟨⟨F,hs,hp,j,hc,hk,?_,E.J,?_⟩⟩
  · intro t
    obtain ⟨m,hm⟩ := hd _ (hf t)
    exact det_descends j hm
  exact fun t ↦ ⟨E.S.ν (f t),E.form _ (hf t)⟩


end Comparison

end BUFM.Dwork.Matching

end
end


-- SGFermatCover
section



/-! # Construction of the connected comparison cover from paired geometric data -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

variable [TopologicalSpace Γ] {B : Type w} [Group B] {pr : Γ →* B}
    {D : Numbers} {M : System δ ι k} {N : System δ ι L}

variable {G : Type w} [TopologicalSpace G] [Group G] {J : G →* B}
    {σ : B →* ℤ} {e : ι ≃ Index D.r} {F : Type u} [Field F] [Finite F]
    {s n p : ℕ} {a : Fin (n+1) ≃ ι} {U₀ : B →* GL ι L}
    [Finite k] [Finite L] [CharP k 2] [CharP L p] [Fact p.Prime]
    {hn : n < Nat.card L}

theorem FermatPair.signedCover (P : FermatPair e pr J σ M N)
    (T : System δ ι k) (E : Binary.SignedTarget a δ (U₀.comp pr) hn)
    (hs : Nat.card F = 2^s) (hp : 0 < s) (j : F →+* k)
    (hc : D.n*(2^s-1) ∣ 2^D.d-1) (hk : Nat.card k = 2^(2*D.d))
    (hd : ∀ g, δ g = 1 → ∃ m, (T.mat g).val = j.mapMatrix m)
    (ht : ∀ g, pr g = 1 → T.mat g = 1)
    (hL : Nat.card L = p) (h₂ : 2 < p) (K₂ : Kantor ι k) (Kp : PrimeKantor ι L p)
    (hδ : IsLocallyConstant δ) (hl : IsLocallyConstant T.mat)
    (hu : IsLocallyConstant (U₀.comp pr)) {x : B} (hx : σ x = -1) (hi : x*x = 1) :
    let A : Comparison δ ι k L := ⟨M,T,N,E.S⟩
    A.LocallyConstant ∧ Nonempty (A.Cover pr.ker) := by
  let A : Comparison δ ι k L := ⟨M,T,N,E.S⟩
  have h : A.LocallyConstant := ⟨hδ,P.d,P.l,hl,E.lc hδ hu⟩
  have H : A.Full pr.ker := by
    apply P.loops.full h hk hL h₂ K₂ Kp
    intro g hg
    have h₁ : δ g = 1 := by rw [P.sign,hg,map_one]
    refine ⟨h₁,ht g hg,?_⟩
    change E.S.mat g = 1
    rw [E.positive g h₁,MonoidHom.comp_apply,hg,map_one]
  have hZ := section_at_zero P.section_zero h P.dense P.first P.second
  obtain ⟨t⟩ := signedTargets T M N E hs hp j hc hk hd
    (f := P.atZero.comp J) P.positive
  refine ⟨h,involution_cover H h hZ t (c := P.atZero x) ?_ ?_⟩
  · rw [P.sign,P.proj,hx]
  rw [← map_mul,hi,map_one]


end Comparison

end BUFM.Dwork.Matching

end
end


-- SGDyadicCover
section




/-! # The comparison component for the prescribed residual representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

open Dwork.Matching.Comparison
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
    {N : Type u} [Field N] [Algebra L N] {Q : FieldView L N}
    {H : Dwork.Numbers} {e : Rows (D.JAny × Fin n) O ≃ Dwork.Index H.r}
    {s ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [CharP k ℓ]
    {D₀ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {D₁ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) k}
    {x : GK L}

omit [NumberField M] [NumberField L] in
theorem signed_cover (Z : FermatPair e pr Q.emb (component t) D₀ D₁)
    (U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k) (hu : IsLocallyConstant U₀) (ho : SignedAux.Orthogonal U₀)
    (hs : Nat.card (ResidueField U.D.D) = 2^s) (hp : 0 < s)
    (hc : H.n*(2^s-1) ∣ 2^H.d-1) (hk : Nat.card (ResidueField R) = 2^(2*H.d))
    (hL : Nat.card k = ℓ) (hℓ : 2*(H.n+1) < ℓ)
    (K₂ : Kantor (Rows (D.JAny × Fin n) O) (ResidueField R))
    (Kp : PrimeKantor (Rows (D.JAny × Fin n) O) k ℓ)
    (hpr : Continuous pr) (ht : Continuous t.part) (he : IsLocallyConstant t.sign)
    (hx : t.sign x = -1) (hi : x*x = 1) :
    ∃ (a : Fin (2*H.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (hn : 2*H.r+4 < Nat.card k)
      (E : Binary.SignedTarget a (component (t.pull pr)) (U₀.comp pr) hn),
      let A : Dwork.Matching.Comparison _ _ _ _ := ⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩
      A.LocallyConstant ∧ Nonempty (A.Cover pr.ker) := by
  have hr : 2*H.r+4 < ℓ := by unfold Dwork.Numbers.n at hℓ; omega
  have hn : 2*H.r+4 < Nat.card k := by rw [hL]; exact hr
  let a := (Fintype.equivFinOfCardEq (rank_eq e)).symm
  obtain ⟨E⟩ := Binary.signed_target a (component (t.pull pr)) (U₀.comp pr) hn (fun g ↦ ho _)
  obtain ⟨hδ,hw⟩ := Y.pulled_lc t f pr hpr ht he
  refine ⟨a,hn,E,Z.signedCover _ E hs hp f hc hk (Y.pulled_descends t f pr)
    (Y.pulled_trivial t f pr) hL (by omega) K₂ Kp hδ hw (hu.comp_continuous hpr) (x := x) ?_ hi⟩
  exact congrArg Units.val hx

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGDyadicSpecialization
section





/-! # Both projective identifications and cyclotomic simplicity over the specialized CM field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)


open Dwork Dwork.Matching
variable {Γ L : Type u} [Group Γ] [Field L] [NumberField L] (t : SignedSource (GK L) (D.conjugate c))
    {R : Type u} [CommRing R] [IsLocalRing R]
    (f : ResidueField U.D.D →+* ResidueField R) (pr : Γ →* GK L)
set_option synthInstance.maxHeartbeats 400000

open Dwork.Matching.Comparison
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Finite (ResidueField R)] [CharP (ResidueField R) 2]
    {N : Type u} [Field N] [Algebra L N] {Q : FieldView L N}
    {H : Dwork.Numbers} {e : Rows (D.JAny × Fin n) O ≃ Dwork.Index H.r}
    {s ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [CharP k ℓ]
    {D₀ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField R)}
    {D₁ : System (component (t.pull pr)) (Rows (D.JAny × Fin n) O) k}
    {x : GK L}

variable {a : Fin (2*H.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*H.r+4 < Nat.card k} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k}
    {E : Binary.SignedTarget a (component (t.pull pr)) (U₀.comp pr) hn}
    {L' K : Type u} [Field L'] [Field K] [Algebra L L'] [Algebra N K]
    [Algebra L' K] {W : FieldView L L'} {Z : FieldView N K} {Q' : FieldView L' K}
    {x' : GK L'}
    {C : (⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker}

omit [NumberField M] [NumberField L] [IsTopologicalGroup Γ] [Finite (ResidueField R)]
    [CharP (ResidueField R) 2] in
theorem signed_specialize
    (P₀ : C.Point W.emb)
    (lc : (⟨D₀,Y.want (t.pull pr) f,D₁,E.S⟩ : Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    (hℓ : 2*(H.n+1) < ℓ) (ht : ∀ y, t.sign (Q.emb y) = 1)
    (hx : t.sign x = -1) (he : W.emb x' = x)
    (hq : ∀ g, Q.emb (Z.emb g) = W.emb (Q'.emb g))
    (hd : SignedAux.Conditions ℓ ((U₀.comp Q.emb).comp Z.emb)) :
    let j := P₀.sectionMap.comp Q'.emb
    let y := P₀.sectionMap x'
    Nonempty (Lift D₀ (Y.want (t.pull pr) f) j y) ∧ Nonempty (Lift D₁ E.S j y) ∧
      (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) ∧
      ∀ (B : Type u) [Field B] (b : k →+* B),
        Binary.SimpleAt b (D₁.mat ∘ (j.comp (Binary.epsBar K ℓ).ker.subtype)) := by
  haveI : Nonempty (Rows (D.JAny × Fin n) O) := ⟨a 0⟩
  have hp (g : GK K) : component t (W.emb (Q'.emb g)) = 1 := by
    rw [← hq]; exact congrArg Units.val (ht _)
  have hm : component t (W.emb x') = -1 := by rw [he]; exact congrArg Units.val hx
  obtain ⟨d,⟨d'⟩⟩ := P₀.specialize lc (σ := component t) (fun _ ↦ rfl) Q'.continuous hp hm
  refine ⟨d,⟨d'⟩,hd.excludes,?_⟩
  intro B _ b
  apply E.cyclotomic b d'
  · intro g
    change component t (pr (P₀.sectionMap (Q'.emb g))) = 1
    rw [P₀.square,hp]
  have her : (U₀.comp pr).comp (P₀.sectionMap.comp Q'.emb) =
      (U₀.comp Q.emb).comp Z.emb := by
    ext g : 1
    simp only [MonoidHom.comp_apply,P₀.square,hq]
  rw [her]
  exact hd

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGSection
section



/-! # A field and a point on the finite comparison cover before change of prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

/-- Arithmetic specialization. The residual images and both
isomorphisms are conclusions of comparison, not inputs here. -/
inductive SignedSection (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q : FieldView L N) (x : GK L)
    (f : ResidueField U.D.D →+* ResidueField k) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N) (ℓ : ℕ) [Fact ℓ.Prime] (B : AlgebraicField L)
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker) : Prop
  | find {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [Algebra N K] [Algebra H K] [Algebra M K] [IsScalarTower M N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K)
    (hr : RealBase H) (hd : Module.finrank H K = 2)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (avoid : w.subfield.fieldRange ⊓ B = ⊥) (P₀ : C.Point w.emb)
    (g : ∀ (x' : GK H) (φ : H →+* ℂ), RealLift φ x' → w.emb x' = x →
      BothRealizations Λ A₀ Y Q' x' f (D₀.mat ∘ P₀.sectionMap) e₀ (algebraMap N K ζ₀) ℓ
        (D₁.mat ∘ (P₀.sectionMap.comp Q'.emb)))

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGFromSection
section




/-! # Using the disjoint field of specialization to obtain both residual conditions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

include E₀ in
theorem from_signed_section (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component ((a.source hx he).pull pr)) (U₀.comp pr) hn}
    (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (lc : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    {B₀ : AlgebraicField N} (hB : FiniteDimensional N B₀)
    (preserved : ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ B₀ = ⊥ → SignedAux.Conditions ℓ ((U₀.comp Q.emb).comp Z.emb))
    (points : ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
      SignedSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C) : DyadicTraceFibre A₀ Y := by
  obtain ⟨B,hf,hg,hb⟩ := I.both_avoid Q a.first Y.prior.finite hB a.degree a.nonreal
  obtain ⟨ht,h₀,_⟩ := a.signed hx he
  cases points B hf hg with
  | @find H K _ _ _ _ _ _ _ _ _ w z Q' hr hd hq hw P₀ g =>
    obtain ⟨x',φ,hφ,hx'⟩ := w.choose_lift hx hr
    obtain ⟨h₁,h₂⟩ := hb H K z w Q' hq hd (show RealLift ψ (w.emb x') by rwa [hx']) hw
    obtain ⟨⟨m⟩,_,hno,habs⟩ := Y.signed_specialize _ f pr P₀ lc hℓ ht h₀ hx' hq (preserved K z h₁)
    exact a.through_companions A₀ E₀ hp h₂ hx he hx' hq P₀.square m hz
      ((g x' φ hφ hx').companions A₀ A hr a.nonreal.over hd hℓ hs hno habs)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGCurve
section






/-! # Arithmetic fibres on a geometric model of the dyadic comparison cover -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

variable {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}

open Specialization

/-- The comparison cover is used before making a global point.
The auxiliary ordinary place is the only prescribed sign on the fibre side. -/
inductive SignedCurve (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q : FieldView L N) (x : GK L)
    (f : ResidueField U.D.D →+* ResidueField k) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N) (ℓ : ℕ) [Fact ℓ.Prime]
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁) : Prop
  | curve (T : C.Scheme Z.atZero D'.m) (bad : Set ℕ) (hb : bad.Finite)
    (fibres : ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → Module.finrank H K = 2 →
    (∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y)) →
    ∀ P : T.X.A →ₐ[L] H, (∀ v : Place H, Primes.below v = ℓ → Small v (P T.X.t) 1) →
    ∀ (x' : GK H) (φ : H →+* ℂ), RealLift φ x' → w.emb x' = x →
      let P₀ := T.sectionAt w P
      GeometricComparison Λ A₀ Y Q' x' (D₀.mat ∘ P₀.sectionMap) e₀ (algebraMap N K ζ₀) ℓ
        (D₁.mat ∘ (P₀.sectionMap.comp Q'.emb)) Z.loops.E (algebraMap H K (P T.X.t)))

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGFromGeometry
section




/-! # From the punctures and the zero section to the dyadic Frobenius comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

include E₀ in
theorem from_signed_geometry (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    (hF : Module.finrank F N + 1 < ℓ)
    (hL : Nat.card k₁ = ℓ) (U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁) (hu : IsLocallyConstant U₁)
    (hU : SignedAux.Orthogonal U₁)
    (hkeep' : ∃ A : AlgebraicField N, FiniteDimensional N A ∧ IsGalois N A ∧
      ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ A = ⊥ → SignedAux.Conditions ℓ ((U₁.comp (W₀.tower Q).emb).comp Z.emb))
    (h₂ : Nat.card (ResidueField U.D.D) = 2^s₀) (hpos : 0 < s₀)
    (hc : D'.n*(2^s₀-1) ∣ 2^D'.d-1) (hk : Nat.card (ResidueField k) = 2^(2*D'.d))
    (K₂ : Dwork.Kantor (Rows (D.JAny × Fin n) O) (ResidueField k))
    (Kp : Dwork.PrimeKantor (Rows (D.JAny × Fin n) O) k₁ ℓ)
    (hpr : Continuous pr)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
    (points : ∀ (b₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (h₀ : 2*D'.r+4 < Nat.card k₁)
      (E : SignedTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
        SignedSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C) :
    DyadicTraceFibre A₀ Y := by
  obtain ⟨ha,hy⟩ := a.continuous hx he
  obtain ⟨_,hn,_⟩ := a.signed hx he
  obtain ⟨b₀,h₀,E,lc,⟨C⟩⟩ := Y.signed_cover _ f pr Z (U₁.comp W₀.emb)
    (hu.comp_continuous W₀.continuous) (fun _ ↦ hU _) h₂ hpos hc hk hL hℓ K₂ Kp hpr ha hy hn hx.square
  obtain ⟨B,hB,_,hkeep⟩ := hkeep'
  apply a.from_signed_section A₀ E₀ A hp hx he hℓ hs hz C lc hB _ (points b₀ h₀ E C)
  intro K _ _ _ Z' hZ'
  have hw : ((U₁.comp W₀.emb).comp Q.emb) = U₁.comp (W₀.tower Q).emb := by
    ext y : 1
    exact congrArg U₁ (W₀.tower_emb Q y)
  rw [hw]
  exact hkeep K Z' hZ'

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
