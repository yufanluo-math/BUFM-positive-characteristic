import KMMixedFiber


-- KMCross
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}
lemma small (hnm : n ≤ m) (v : Place K) (p : Ix.{u} n) (A : FiniteLevel K n) (B : FiniteLevel K m) :
    ∃ t : (panel v).Fˣ, ∀ x : Ix.{u} n → (panel v).F, Close v p t x →
      ∃ k : LocalGL n v, k ∈ (panel v).hyp (Ix.{u} n) ∧ k ∈ A.group v ∧ grow hnm k ∈ B.group v ∧
        k.val = Matrix.updateRow 1 p x := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI := (placeTopology v).sep
  letI : CompactSpace (panel v).O := isCompact_iff_compactSpace.mp (placeTopology v).cp
  let H := (panel v).hyp (Ix.{u} n)
  let C := (H : Set (LocalGL n v)) \ (↑(A.group v) ∩ grow hnm ⁻¹' (↑(B.group v) : Set (LocalGL m v)))
  have hC : IsCompact C := ((placeTopology v).compact_gl _).diff ((A.opened v).inter ((B.opened v).preimage (continuous_grow hnm)))
  have h1 : (1 : Matrix (Ix.{u} n) _ (panel v).F) ∉ Units.val '' C := by
    rintro ⟨k,hk,e⟩
    have h : k = 1 := Units.ext e
    rw [h] at hk
    exact hk.2 ⟨(A.group v).one_mem ,by change grow hnm (1:LocalGL n v) ∈ B.group v;rw [map_one];exact (B.group v).one_mem⟩
  let E := (panel v).F × (Ix.{u} n → (panel v).O)
  let y (a : E) (i : Ix.{u} n) := rowOne (panel v).F p i + a.1 * (a.2 i).val
  let f (a : E) := Matrix.updateRow (1 : Matrix (Ix.{u} n) _ (panel v).F) p (y a)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    by_cases h : i = p
    · subst i
      simp only [f,Matrix.updateRow_self,y]
      exact continuous_const.add (continuous_fst.mul
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)))
    simp only [f,Matrix.updateRow_ne h]; exact continuous_const
  let U : Set E := {a | a.1 * (panel v).π⁻¹ ∈ (panel v).O} ∩ f ⁻¹' (Units.val '' C)ᶜ
  have hU : IsOpen U := ((placeTopology v).op.preimage
    (continuous_fst.mul continuous_const)).inter
      ((hC.image Units.continuous_val).isClosed.isOpen_compl.preimage hf)
  have h0 : {(0 : (panel v).F)} ×ˢ Set.univ ⊆ U := by
    rintro ⟨_,b⟩ ⟨ha,_⟩
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    refine ⟨by simp; exact (panel v).O.zero_mem,?_⟩
    change f (0,b) ∉ Units.val '' C
    have e : f (0,b) = 1 := by
      ext i j
      by_cases h : i = p
      · subst i;simp [f,y,rowOne]
      simp only [f,Matrix.updateRow_ne h]
    rwa [e]
  obtain ⟨U₀,V,hU₀,_,hZ,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hU h0
  obtain ⟨t,ht⟩ := local_slot v U₀ (hU₀.mem_nhds (hZ rfl))
  refine ⟨t,fun x hx ↦ ?_⟩
  let b (i) : (panel v).O := ⟨_,hx i⟩
  have hm : (t.val,b) ∈ U := h ⟨ht,hV (Set.mem_univ _)⟩
  have he : y (t.val,b) = x := by
    funext i
    change _ + t.val * ((x i - _) / t.val) = _
    rw [mul_div_cancel₀ _ t.ne_zero,add_sub_cancel]
  let a : (panel v).O := ⟨_,hm.1⟩
  have hat : (panel v).π * a.val = t.val := by
    change _ * (t.val * (panel v).π⁻¹) = _
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (panel v).nonzero,mul_one]
  have hi : ∀ i, x i ∈ (panel v).O := by
    rw [←he]
    intro i
    apply (panel v).O.add_mem (Panel.Place.hyp_entry H.one_mem p i)
    exact (panel v).O.mul_mem (hat ▸ (panel v).O.mul_mem (panel v).integral a.property) (b i).property
  have hp : x p - 1 = (panel v).π * (a * b p).val := by
    conv_lhs => rw [←he]
    simp [y,rowOne,←mul_assoc,hat]
  obtain ⟨k,hk,ek⟩ := hyp_update (panel v) p x hi ⟨_,hp⟩
  have hk' : k ∈ A.group v ∧ grow hnm k ∈ B.group v := by
    by_contra hn
    exact hm.2 ⟨k,⟨hk,hn⟩,by rw [ek];unfold f;rw [he]⟩
  exact ⟨k,hk,hk'.1,hk'.2,ek⟩

lemma grow_place (h : n ≤ m) (v : Place K) (k : LocalGL n v) :
    grow h (placeIn v n k) = placeIn v m (grow h k) := by
  apply joint
  · simp only [grow_split,placeIn,MonoidHom.comp_apply,split_finite,map_one]
  intro w
  rw [grow_entry]
  rcases eq_or_ne w v with rfl|he
  · rw [entry_here,entry_here]
  rw [entry_away he,entry_away he,map_one]

lemma close_grow (h : n ≤ m) (g : LocalGL n v) (t : (panel v).Fˣ) (p : Ix.{u} n) :
    Close v (put h p) t ((grow h g).val (put h p)) ↔ Close v p t (g.val p) := by
  constructor
  · intro hh i
    specialize hh (put h i)
    rw [Nest.inside,rowOne,one_put] at hh
    exact hh
  intro hh i
  rcases Nest.cases h i with ⟨j,rfl⟩|hi
  · rw [Nest.inside,rowOne,one_put]
    exact hh j
  rw [Nest.active _ _ _ _ (.inr hi),rowOne,sub_self,zero_div]
  exact (panel v).O.zero_mem

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}

def Pair (x : X.V) (y : Y.V) (g : Ambient K n) (f : Ambient K m) (c : Ambient K n) (d : Ambient K m) :=
  wh x (g*c) * conj (wh y (f*d))

def Compare (x : X.V) (y z : Y.V) (g : Ambient K n) (f : Ambient K m)
    (g' : Ambient K n) (f' : Ambient K m) :=
  (∀ c d, Pure c → Pure d → Pair x y g f c d = 0) ∨
    (Periodic.level g = Periodic.level g' ∧ ∀ c d, Pure c → Pure d →
      Pair x y g f c d = Pair x z g' f' c d)

variable {x : X.V} {y z' w : Y.V} {g g' g'' : Ambient K n} {f f' f'' : Ambient K m}

lemma Compare.refl (x : X.V) (y : Y.V) (g : Ambient K n) (f : Ambient K m) : Compare x y y g f g f :=
  Or.inr ⟨rfl,fun _ _ _ _ ↦ rfl⟩

lemma Compare.trans (he : Compare x y z' g f g' f') (hf : Compare x z' w g' f' g'' f'') :
    Compare x y w g f g'' f'' := by
  rcases he with H|⟨hg,He⟩
  · exact Or.inl H
  rcases hf with H|⟨hh,Hf⟩
  · exact Or.inl fun b d hb hd ↦ (He b d hb hd).trans (H b d hb hd)
  exact Or.inr ⟨hg.trans hh,fun b d hb hd ↦ (He b d hb hd).trans (Hf b d hb hd)⟩

lemma compare_upper (h : n ≤ m) (x : X.V) (y : Y.V) (g : Ambient K n) (f : Ambient K m)
    {u : Ambient K n} (hu : UnitUpper u) : Compare x y y g f (u*g) (grow h u*f) := by
  right
  refine ⟨by rw [level_add,level_upper hu,zero_add],?_⟩
  intro b d _ _
  have hn : (AdditiveBox.datum K).phase u * conj ((AdditiveBox.datum K).phase u) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show ‖(AdditiveBox.datum K).phase u‖ = 1 from (AdditiveBox.datum K).unit _];simp
  rw [Pair,Pair,mul_assoc u,mul_assoc (grow _ u),wh_left _ hu,wh_left _ ((Nest.upper_iff h _).mpr hu),
    grow_phase,map_mul,mul_mul_mul_comm,hn,one_mul]

lemma compare_local (h : n ≤ m) (x : X.V) (y : Y.V) (v : Place K) (g : Ambient K n) (f : Ambient K m)
    {k : LocalGL n v} (hk : k ∈ (panel v).hyp _)
    (hx : (functions X).localAt v k x = x) (hy : (functions Y).localAt v (grow h k) y = y) :
    Compare x y y g f (g*placeIn v n k) (f*placeIn v m (grow h k)) :=
  Or.inr ⟨by rw [level_add,hyp_level k hk,add_zero],
    fun _ _ hb hd ↦ congrArg₂ (·*·) (local_stable x v g hx hb)
      (congrArg _ (local_stable y v f hy hd))⟩

def Combed (h : n ≤ m) (x : X.V) (y z : Y.V) (v : Place K) (r : ℕ) :=
    ∀ (g : Ambient K n) (f : Ambient K m), entry v m f = grow h (entry v n g) →
      Active r (entry v n g) → Compare x y z g f (clean v g) (clean v f)

lemma prepare (h : n ≤ m) (v : Place K) (p : Ix.{u} n) (x : X.V) (y z : Y.V)
    (H : Combed h x z y v (idx p)) :
    ∃ t : (panel v).Fˣ, ∀ (g : Ambient K n) (f : Ambient K m), entry v m f = grow h (entry v n g) →
      Active (idx p+1) (entry v n g) → Close v p t ((entry v n g).val p) →
      Compare x z y g f (clean v g) (clean v f) := by
  obtain ⟨A,hA⟩ := X.smooth x
  obtain ⟨B,hB⟩ := Y.smooth z
  obtain ⟨t,ht⟩ := Cross.small h v p A B
  refine ⟨t,fun g f ef ha hc ↦ ?_⟩
  obtain ⟨k,hk,hkA,hkB,ek⟩ := ht _ hc
  obtain ⟨u,hu,he⟩ := correct ha ek
  let g' := placeIn v n u * (g*placeIn v n k⁻¹)
  let f' := placeIn v m (grow h u) * (f*placeIn v m (grow h k⁻¹))
  have h' : Active (idx p) (entry v n g') := by
    unfold g';rw [map_mul,map_mul,entry_here,entry_here];exact he
  have hf : entry v m f' = grow h (entry v n g') := by
    simp only [g',f',map_mul,entry_here,ef]
  have h1 := H g' f' hf h'
  have eq : clean v g' = clean v g := clean_shift _ _ _ _
  have eq' : clean v f' = clean v f := clean_shift _ _ _ _
  rw [eq,eq'] at h1
  have h2 := compare_upper h x z (g*placeIn v n k⁻¹) (f*placeIn v m (grow h k⁻¹)) (place_upper hu)
  rw [grow_place] at h2
  refine Compare.trans (compare_local h x z v g f ((panel v).hyp _ |>.inv_mem hk) ?_ ?_)
    (h2.trans h1)
  · exact hA _ (A.one_mem_product v _ ((A.group _).inv_mem hkA))
  rw [map_inv]
  exact hB _ (B.one_mem_product v _ ((B.group _).inv_mem hkB))

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}

lemma single (hm : n < m) (hv : v ∈ S) (x : X.V) (y : Y.V) (hy : y ∈ fixedAt Y Sᶜ)
    (r : ℕ) (hr : r ≤ n) :
    ∃ z ∈ fixedAt Y Sᶜ, (∀ g, entry v m g = 1 → wh z g = wh y g) ∧ Combed hm.le x z y v r := by
  induction r with
  | zero =>
    refine ⟨y,hy,fun _ _ ↦ rfl,fun g f ef hg ↦ ?_⟩
    have e : entry v n g = 1 := Units.ext (Matrix.ext fun i k ↦ hg i k (.inl (Nat.zero_le _)))
    simp only [clean,ef,e,map_one,inv_one,mul_one]
    exact Compare.refl _ _ _ _
  | succ r ih =>
    let p : Ix.{u} n := ⟨⟨r,hr⟩⟩
    let j : Ix.{u} m := ⟨⟨r+1,hr.trans_lt hm⟩⟩
    have hp : idx (put hm.le p) + 1 = idx j := rfl
    obtain ⟨z,hz,heq,H⟩ := ih (by omega)
    obtain ⟨t,ht⟩ := Cross.prepare hm.le v p x y z H
    obtain ⟨w,hw,hw'⟩ := spot hv hp t z hz
    refine ⟨w,hw,?_,?_⟩
    · intro g hg
      have ha : Active (idx j) (entry v m g) := by rw [hg];exact fun _ _ _ ↦ rfl
      rw [hw' _ ha,heq _ hg,hg]
      exact if_pos (Close.one _ _ _)
    intro g f ef hg
    have e (d : Ambient K m) (hd : Pure d) : wh w (f*d) =
        if Close v p t ((entry v n g).val p) then wh z (f*d) else 0 := by
      have he' : entry v m (f*d) = grow hm.le (entry v n g) := by rw [map_mul,hd.entry_eq,mul_one,ef]
      rw [hw' _ (by rw [he'];exact (active_iff _ _ _).mpr hg)]
      simp only [he',close_grow]
    by_cases hc : Close v p t ((entry v n g).val p)
    · refine Compare.trans (g':=g) (f':=f) (Or.inr ⟨rfl,?_⟩) (ht g f ef hg hc)
      intro b d _ hd
      rw [Pair,Pair,e d hd,if_pos hc]
    left
    intro b d _ hd
    rw [Pair,e d hd,if_neg hc,map_zero,mul_zero]

def Drops (s : Finset (Place K)) (g r : Ambient K n) :=
    (Periodic.split K n r).1 = (Periodic.split K n g).1 ∧
    ∀ v, entry v n r = if v ∈ s then 1 else entry v n g

lemma Drops.empty (g : Ambient K n) : Drops ∅ g g := ⟨rfl,fun v ↦ by simp⟩

lemma Drops.insert {s : Finset (Place K)} {g r : Ambient K n}
    (h : Drops s (clean v g) r) : Drops (insert v s) g r := by
  refine ⟨h.1.trans (clean_arch _ _),fun w ↦ ?_⟩
  rw [h.2]
  rcases eq_or_ne w v with rfl|e
  · simp [clean_one]
  simp [e,clean_other e]

lemma many (hm : n < m) (x : X.V) (y : Y.V) (h : y ∈ fixedAt Y Sᶜ)
    (s : Finset (Place K)) (hs : ∀ v ∈ s, v ∈ S) :
    ∃ z ∈ fixedAt Y Sᶜ, (∀ g, (∀ v ∈ S, entry v m g = 1) → wh z g = wh y g) ∧
      ∀ (g : Ambient K n) (f : Ambient K m), (∀ v ∈ s, entry v m f = grow hm.le (entry v n g)) →
        ∃ r t, Drops s g r ∧ Drops s f t ∧ Compare x z y g f r t := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨y,h,fun _ _ ↦ rfl,fun g f _ ↦ ⟨g,f,Drops.empty _,Drops.empty _,Compare.refl _ _ _ _⟩⟩
  | @insert v s hv ih =>
    obtain ⟨z,hz,he,H⟩ := ih (fun w hw ↦ hs _ (Finset.mem_insert_of_mem hw))
    obtain ⟨a,ha,he',F⟩ := Cross.single hm (hs v (Finset.mem_insert_self _ _)) x z hz n le_rfl
    refine ⟨a,ha,fun g hg ↦ (he' g (hg v (hs _ (Finset.mem_insert_self _ _)))).trans
      (he g hg),fun g f hg ↦ ?_⟩
    obtain ⟨r,t,hr,ht,hc⟩ := H (clean v g) (clean v f) (fun w hw ↦ by
      have ew : w ≠ v := fun e ↦ hv (e ▸ hw)
      rw [clean_other ew,clean_other ew];exact hg _ (Finset.mem_insert_of_mem hw))
    have h0 : Active n (entry v n g) := by
      intro i j h
      have hi : idx i < n := i.down.isLt
      have hj : idx j < n := j.down.isLt
      omega
    exact ⟨r,t,hr.insert,ht.insert,(F _ _ (hg _ (Finset.mem_insert_self _ _)) h0).trans hc⟩

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}

lemma good {x : X.V} (hx : x ∈ fixedAt X Sᶜ)
    {a g r : Ambient K n} (ha : ∀ v ∈ S, entry v n a = 1) (hg : Standard S g)
    (hr : (Periodic.split K n r).1 = (Periodic.split K n (a*g)).1)
    (her : ∀ v, entry v n r = if v ∈ S then 1 else entry v n (a*g)) :
    Periodic.level r = Periodic.level (a*inf g) ∧
      ∀ c, Pure c → wh x (r*c) = wh x (a*inf g*c) := by
  let f := (a*inf g)⁻¹*r
  let z := (Periodic.split K n f).2
  have hz : f = Periodic.finitePart K n z := by
    apply (Periodic.split K n).injective
    rw [split_finite]
    apply Prod.ext
    · unfold f;rw [map_mul,map_inv,map_mul,Prod.fst_mul,Prod.fst_inv,Prod.fst_mul,split_inf,hr,
        map_mul,Prod.fst_mul];exact inv_mul_cancel _
    rfl
  have he (v : Place K) : projection v n z = if v ∈ S then 1 else entry v n g := by
    change entry v n f = _
    unfold f
    rw [map_mul,map_inv,map_mul,(pure_inf _).entry_eq,mul_one,her]
    by_cases h : v ∈ S
    · rw [if_pos h,if_pos h,ha _ h,inv_one,mul_one]
    rw [if_neg h,if_neg h,map_mul,inv_mul_cancel_left]
  have hb : z ∈ FiniteLevel.Basics K n := by
    refine Subgroup.mem_iInf.mpr fun v ↦ ?_
    change projection v n z ∈ (panel v).hyp _
    rw [he]
    split
    · exact Subgroup.one_mem _
    next h => exact hg ⟨v,h⟩
  have h1 : ∀ v ∈ S, projection v n z = 1 := fun v h ↦ (he v).trans (if_pos h)
  have e : r = a*inf g*Periodic.finitePart K n z := by rw [←hz];exact (mul_inv_cancel_left _ _).symm
  rw [e]

  exact ⟨by rw [level_add,basic_level _ hb,add_zero],fun _ hc ↦ wh_good hx z hb h1 _ hc⟩

def Adapted (h : n ≤ m) (A : Anchor X S a) (B D : Anchor Y S b) :=
  ∀ g : Ambient K n, Standard S g →
    Compare A.x D.x B.x (a*g) (b*grow h g) (a*inf g) (b*grow h (inf g))

theorem adapt (hm : n < m) (hS : S.Finite) (hc : Coupled S h p a b)
    (A : Anchor X S a) (B : Anchor Y S b) :
    ∃ D : Anchor Y S b, D.b = B.b ∧ wh D.x (b*D.b) = wh B.x (b*B.b) ∧ Adapted h A B D := by
  obtain ⟨z,hz,he,H⟩ := Cross.many hm A.x B.x (fixed_anchor B) hS.toFinset
    (fun _ h ↦ hS.mem_toFinset.mp h)
  have e : wh z (b*B.b) = wh B.x (b*B.b) := he _ (fun v hv ↦ by
    rw [map_mul,hc.bad v hv,B.pure.entry_eq,one_mul])
  refine ⟨⟨z,B.b,B.pure,B.balanced,fun v ↦ hz v.val v.property,e.trans_ne B.nonzero⟩,
    rfl,e,fun g hg ↦ ?_⟩
  obtain ⟨r,t,hr,ht,hq⟩ := H (a*g) (b*grow h g) (fun v hv ↦ by
    have hv' := hS.mem_toFinset.mp hv
    rw [map_mul,hc.bad v hv',map_mul,hc.small.bad v hv',one_mul,one_mul,grow_entry])
  have ha := good (fixed_anchor A) hc.small.bad hg hr.1
    (by simpa only [hS.mem_toFinset] using hr.2)
  have hb := good (fixed_anchor B) hc.bad (grow_standard h hg) ht.1
    (by simpa only [hS.mem_toFinset] using ht.2)
  have eq : inf (grow h g) = grow h (inf g) := by rw [inf,inf,grow_archPart,grow_split]
  rw [eq] at hb
  exact hq.trans (Or.inr ⟨ha.1,fun c d hc hd ↦ congrArg₂ (·*·) (ha.2 c hc) (congrArg _ (hb.2 d hd))⟩)

open Angular
variable {r : ℕ} {B : Fin (r+1) → Track K m} (P : Fin (r+1) → Film K m)
  {x : X.V} {y z' : Y.V} {g g' : Ambient K n} {f f' : Ambient K m}

def coupledVal (x : X.V) (y : Y.V) (c : Ambient K n) (d : Ambient K m)
    (B : Fin (r+1) → Track K m) (P : Fin (r+1) → Film K m)
    (g : Ambient K n) (f : Ambient K m) := wh x (g*c) * conj (response B P d wh y f)

lemma expansion : coupledVal x y c d B P g f = ∫ t : Fin (r+1) → Variables K m,
      ∫ u : Fin (r+1) → Variables K m, conj (tensor P t u) * Pair x y g f c (run B d t u) := by
  simp only [coupledVal,response,Angular.spread,Angular.blend,←integral_conj,map_mul,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Pair]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only;ring)

lemma Compare.transport (he : Compare x y z' g f g' f')
    (hc : Pure c) (hd : Pure d) (hB : ConstantFinite B) :
    coupledVal x y c d B P g f = 0 ∨ (Periodic.level g = Periodic.level g' ∧
      coupledVal x y c d B P g f = coupledVal x z' c d B P g' f') := by
  rcases he with h₀|⟨hl,H⟩
  · left
    rw [expansion]
    have e (t u : Fin (r+1) → Variables K m) := h₀ c (run B d t u) hc (run_pure hd hB t u)
    simp only [e,mul_zero,integral_zero]
  right
  refine ⟨hl,?_⟩
  rw [expansion,expansion]
  have e (t u : Fin (r+1) → Variables K m) := H c (run B d t u) hc (run_pure hd hB t u)
  simp only [e]

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMCrop
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

lemma grow_tube (h : n ≤ m) [TopologicalSpace R] [IsTopologicalRing R]
    {U : Set (AL R n)} (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : AL R m), ∀ x : AL R n, grow h x ∈ W → x ∈ U := by
  let f (x : AL R m) := x.val.submatrix (put h) (put h)
  have hf : Continuous f := continuous_matrix fun i j ↦
    Units.continuous_val.matrix_elem (put h i) (put h j)
  let F (x : AL R m) := (f x,MulOpposite.op (f x⁻¹))
  have hF : Continuous F := hf.prodMk (MulOpposite.continuous_op.comp (hf.comp continuous_inv))
  have he (x : AL R n) : F (grow h x) = Units.embedProduct _ x := by
    have e (y : AL R n) : f (grow h y) = y.val := Matrix.ext (fun _ _ ↦ inside h y _ _)
    unfold F
    rw [←map_inv,e,e]
    rfl
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hU
  obtain ⟨T,hT,ht⟩ := mem_comap.mp hU
  refine ⟨F ⁻¹' T,hF.continuousAt.preimage_mem_nhds ?_,fun x hx ↦ ht ?_⟩
  · simpa only [←he,map_one] using hT
  change F (grow h x) ∈ T at hx
  rwa [he] at hx

lemma grow_update (h : n ≤ m) (q : AL R n) (p : Ix.{u} n) {k : AL R m}
    (hk : (k⁻¹).val = Matrix.updateRow 1 (put h p) ((grow h q).val (put h p))) :
    ∃ c : AL R n, k = grow h c ∧ (c⁻¹).val = Matrix.updateRow 1 p (q.val p) := by
  have ha : Active n k⁻¹ := by
    intro i j hi
    rw [hk,Matrix.updateRow_apply]
    split
    next he =>
      subst i
      exact active h q _ _ hi
    rfl
  obtain ⟨r,hr⟩ := realize h ha
  refine ⟨r⁻¹,by rw [map_inv,←hr,inv_inv],?_⟩
  rw [inv_inv]
  apply Matrix.ext
  intro i j
  rw [←inside h r,←hr,hk,Matrix.updateRow_apply,Matrix.updateRow_apply]
  simp only [(put_inj h).eq_iff,inside,one_put]

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open Angular
variable {p : Ix.{u} n} {a : Ambient K n} {b d : Ambient K m} {Y' : ClassicalSpace K m}
    {x : X.V} {y : Y'.V} {U W : Set (Ambient K n)} {T : Set (Ambient K m)}
    {B : Fin i → Track K m} {P : Fin i → Film K m}

def Cap (x : X.V) (y : Y'.V) (a : Ambient K n) (b d : Ambient K m) (U : Set (Ambient K n))
    (q : Factor K n) (z : ℂ) :=
  ∃ r : ℝ, 0 ≤ r ∧ ∃ c ∈ U, (r ≠ 0 → level (archPart K n q) = level c) ∧
    ∀ s, wh x (a * archPart K n q * s) * conj z =
      (r:ℂ) * (wh x (a*(c*s)) * conj (wh y (b*d)))

def Mold (h : n ≤ m) (x : X.V) (y : Y'.V) (a : Ambient K n) (b d : Ambient K m)
    (U : Set (Ambient K n)) (B : Fin i → Track K m) (P : Fin i → Film K m) :=
  response B P d wh y b = wh y (b*d) ∧
    ∀ q : Factor K n, Active i q →
      Cap x y a b d U q (response B P d wh y (b * archPart K m (grow h q)))

lemma move_cap (h : n ≤ m) (ha : (split K n a).1 = 1) (hb : (split K m b).1 = 1)
    (x : X.V) (y : Y'.V) (d : Ambient K m) (s : Ambient K n)
    (B : Fin i → Track K m) (P : Fin i → Film K m)
    (q k : Factor K n) {u : Factor K n} (hu : UnitUpper u) :
    wh x (a * archPart K n (u*(q*k)) * ((archPart K n k)⁻¹ * s)) *
      conj (response B P d wh y (b * archPart K m (grow h (u*(q*k))))) =
    wh x (a * archPart K n q * s) *
      conj (response B P d wh y (b * archPart K m (grow h q) * archPart K m (grow h k))) := by
  let t := archPart K n u
  let r := a * archPart K n q
  let l := archPart K n k
  have e : a * archPart K n (u*(q*k)) = t * (r*l) := by
    unfold t r l
    rw [map_mul,map_mul,←mul_assoc a,(arch_commute ha _).eq]
    simp only [mul_assoc]
  have e' : b * archPart K m (grow h (u*(q*k))) =
      grow h t * (b * archPart K m (grow h q) * archPart K m (grow h k)) := by
    unfold t
    rw [map_mul,map_mul,map_mul,map_mul,←mul_assoc b,(arch_commute hb _).eq,grow_archPart]
    simp only [mul_assoc]
  have ht : UnitUpper t := arch_upper hu
  have hn : (datum K).phase t * conj ((datum K).phase t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show ‖(datum K).phase t‖ = 1 from (datum K).unit _];simp
  rw [e,e']
  change wh x (t*(r*l)*(l⁻¹*s))*_ = _
  rw [mul_assoc t,mul_assoc r,mul_inv_cancel_left,wh_left _ ht,
    response_upper _ _ _ _ _ ((upper_iff h _).mpr ht),grow_phase,map_mul,mul_mul_mul_comm,hn,one_mul]

lemma mold_step (ha : (split K n a).1 = 1) (hb : (split K m b).1 = 1) (hU : U ∈ 𝓝 1)
    (hW : W*W ⊆ U) (hT : ∀ l : Ambient K n, grow h l ∈ T → l ∈ W)
    (hf : Mold h x y a b d W B P) (he : idx p = i)
    {R : Route K m (Variables K m)} {D : Film K m} (hd : Patch (put h p) T R D)
    (q : Factor K n) (hq : Active (i+1) q) :
    Cap x y a b d U q (ready (put h p) R D B P b d y (grow h q)) := by
  let w := frame K m ((grow h q).val (put h p))
  change Cap _ _ _ _ _ _ _ (D.f w * response B P d wh y
    (b * archPart K m (grow h q) * archPart K m (R.k w)))
  by_cases hz : D.f w = 0
  · rw [hz,zero_mul]
    exact ⟨0,le_rfl,1,mem_of_mem_nhds hU,fun h ↦ (h rfl).elim,fun _ ↦ by simp⟩
  obtain ⟨k,hk,ek⟩ := grow_update h q p (k:=R.k w)
    (by simpa only [w,ContinuousLinearEquiv.symm_apply_apply] using hd.back _ hz)
  have hm : (archPart K n k)⁻¹ ∈ W := by
    apply hT
    rw [map_inv,grow_archPart,←hk];exact hd.small _ hz
  rw [hk]
  obtain ⟨u,hu,hu'⟩ := CyclicForms.Journal.PrimeEval.Terminal.Shrink.correct (by rw [he];exact hq) ek
  rw [inv_inv,he] at hu'
  obtain ⟨r,hr,c,hc,hl,hf'⟩ := hf.2 _ hu'
  let l := archPart K n k
  refine ⟨‖D.f w‖ * r,mul_nonneg (norm_nonneg _) hr,c*l⁻¹,hW (Set.mul_mem_mul hc hm),?_,?_⟩
  · intro hn
    have h' := hl (right_ne_zero_of_mul hn)
    rw [map_mul,map_mul,level_add,level_upper (arch_upper hu),zero_add,level_add] at h'
    have h0 : level l + level l⁻¹ = 0 := by rw [←level_add,mul_inv_cancel,level_one]
    change level (archPart K n q) + level l = level c at h'
    rw [level_add,←h',add_assoc,h0,add_zero]
  intro s
  have h' := hf' (l⁻¹*s)
  rw [move_cap h ha hb _ _ _ _ _ _ q k hu,←mul_assoc c] at h'
  have hdw : conj (D.f w) = (‖D.f w‖ : ℂ) := (congrArg conj (hd.positive w)).trans (Complex.conj_ofReal _)
  rw [map_mul,hdw,Complex.ofReal_mul,mul_left_comm,mul_assoc (‖D.f w‖:ℂ),h']

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Nest
open FormTests
variable {m i : ℕ} {R T : Type u} [CommRing R] [CommRing T]
  {h : n ≤ m} {q : AL R n} {g : AL R m}

open Angular
variable {p : Ix.{u} n} {a : Ambient K n} {b d : Ambient K m} {Y' : ClassicalSpace K m}
    {x : X.V} {y : Y'.V} {U W : Set (Ambient K n)} {T : Set (Ambient K m)}
    {B : Fin i → Track K m} {P : Fin i → Film K m}

lemma extend_mold {j : Ix.{u} m}
    (ha : (split K n a).1 = 1) (hb : (split K m b).1 = 1) (hy : OnUnitarySpectrum Y')
    (hU : U ∈ 𝓝 1) (hW : W*W ⊆ U) (hT : ∀ l : Ambient K n, grow h l ∈ T → l ∈ W)
    (hf : Mold h x y a b d W B P) (he : idx p = i) (hj : idx j = i+1)
    {R : Route K m (Variables K m)} {D : Film K m} (hd : Patch (put h p) T R D) :
    Mold h x y a b d U (Fin.snoc B (innerArc j R)) (Fin.snoc P D) := by
  have hj' : idx (put h p)+1 = idx j := by rw [put_idx,he,hj]
  constructor
  · have e := ready_inner hb hy hj' hj R D B P d y 1 (fun _ _ _ ↦ rfl)
    rw [map_one,mul_one] at e
    rw [e]
    change D.f (mark K (put h p)) * response B P d wh y
      (b * archPart K m 1 * archPart K m (R.k (mark K (put h p)))) = _
    rw [hd.normal,hd.base,map_one,mul_one,mul_one,one_mul,hf.1]
  intro q hq
  rw [ready_inner hb hy hj' hj _ _ _ _ _ _ (grow h q) ((active_iff h _ _).mpr hq)]
  exact mold_step ha hb hU hW hT hf he hd _ hq

theorem partial_mold (h : n ≤ m) (ha : (split K n a).1 = 1) (hb : (split K m b).1 = 1)
    (hy : OnUnitarySpectrum Y') (x : X.V) (y : Y'.V) (d : Ambient K m)
    {U : Set (Ambient K n)} (hU : U ∈ 𝓝 1) (i : ℕ) (hi : i < n) :
    ∃ (B : Fin i → Track K m) (P : Fin i → Film K m),
      ConstantFinite B ∧ Mold h x y a b d U B P := by
  induction i generalizing U with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i ↦ Fin.elim0 i,response_zero _ _ _ _ _,fun q hq ↦ ?_⟩
    have eq : q = 1 := Units.ext (Matrix.ext fun i j ↦ hq i j (.inl (Nat.zero_le _)))
    rw [eq,map_one,map_one,mul_one,response_zero]
    exact ⟨1,zero_le_one,1,mem_of_mem_nhds hU,fun _ ↦ by rw [map_one],
      fun _ ↦ by rw [map_one,mul_one,one_mul,Complex.ofReal_one,one_mul]⟩
  | succ i ih =>
    obtain ⟨W,ho,hw,he⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨B,P,hB,hf⟩ := ih (ho.mem_nhds hw) (by omega)
    let p : Ix.{u} n := ⟨⟨i,by omega⟩⟩
    let j : Ix.{u} m := ⟨⟨i+1,hi.trans_le h⟩⟩
    obtain ⟨T,ht,hT⟩ := grow_tube h (ho.mem_nhds hw)
    obtain ⟨R,D,hd⟩ := patch_exists (put h p) ht
    exact ⟨Fin.snoc B (innerArc j R),Fin.snoc P D,
      snoc_finite hB _ (inner_stable _ _),extend_mold ha hb hy hU he hT hf rfl rfl hd⟩

theorem final_mold (h : n ≤ m) (ha : (split K n a).1 = 1) (hb : (split K m b).1 = 1)
    (hy : OnUnitarySpectrum Y') (x : X.V) (y : Y'.V) (d : Ambient K m)
    {U : Set (Ambient K n)} (hU : U ∈ 𝓝 1) {j : Ix.{u} m} (hp : idx p+1 = n) (hj : idx j=n) :
    ∃ (B : Fin (idx p+1) → Track K m) (P : Fin (idx p+1) → Film K m),
      ConstantFinite B ∧ (∃ R, B (Fin.last (idx p)) = innerArc j R) ∧ Mold h x y a b d U B P := by
  obtain ⟨W,ho,hw,he⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨B,P,hB,hf⟩ := partial_mold h ha hb hy x y d (ho.mem_nhds hw) (idx p) p.down.isLt
  obtain ⟨T,ht,hT⟩ := grow_tube h (ho.mem_nhds hw)
  obtain ⟨R,D,hd⟩ := patch_exists (put h p) ht
  exact ⟨Fin.snoc B (innerArc j R),Fin.snoc P D,snoc_finite hB _ (inner_stable _ _),
    ⟨R,Fin.snoc_last _ _⟩,extend_mold ha hb hy hU he hT hf rfl (hj.trans hp.symm) hd⟩

end Nest
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMDuo
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}

open Angular

structure Shaped {r : ℕ} (h : n ≤ m) (A : Anchor X S a) (D : Anchor Y S b)
    (B : Fin (r+1) → Track K m) (P : Fin (r+1) → Film K m) : Prop where
  stable : ConstantFinite B
  exact_at_one : coupledVal A.x D.x A.b D.b B P a b = 1
  small : ∀ q : Factor K n,
    let z := coupledVal A.x D.x A.b D.b B P (a * Periodic.archPart K n q)
      (b * Periodic.archPart K m (grow h q))
    0 ≤ z.re ∧ (z ≠ 0 → Periodic.level (Periodic.archPart K n q) ∈ Set.Icc (-1:ℝ) 1)

theorem shape {j : Ix.{u} m} (hc : Coupled S h p a b) (hj : idx j = n)
    (hy : OnUnitarySpectrum Y)
    (A : Anchor X S a) (D : Anchor Y S b)
    (hA : wh A.x (a*A.b) = 1) (hD : wh D.x (b*D.b) = 1) :
    ∃ (B : Fin (idx p+1) → Track K m) (P : Fin (idx p+1) → Film K m),
      Shaped h A D B P ∧ ∃ R, B (Fin.last (idx p)) = innerArc j R := by
  let U := {g : Ambient K n | 0 < (wh A.x (a*(g*A.b))).re ∧ Periodic.level g ∈ Set.Icc (-1:ℝ) 1}
  have hU : U ∈ 𝓝 1 := by
    have hh : Continuous (fun g ↦ (wh A.x (a*(g*A.b))).re) :=
      Complex.continuous_re.comp ((wh_stage A.x).cont.comp
        (continuous_const.mul (continuous_id.mul continuous_const)))
    exact inter_mem ((hh.tendsto _).eventually
      (lt_mem_nhds (show 0 < (wh A.x (a*(1*A.b))).re by rw [one_mul,hA];exact zero_lt_one)))
      ((level_cont.tendsto _).eventually (Icc_mem_nhds
        (by rw [level_one];norm_num) (by rw [level_one];norm_num)))
  obtain ⟨B,P,hB,hr,he,hf⟩ := final_mold h hc.small.arch hc.arch hy A.x D.x D.b hU hc.small.last hj
  refine ⟨B,P,⟨hB,?_,fun q ↦ ?_⟩,hr⟩
  · rw [coupledVal,hA,he,hD,map_one,mul_one]
  obtain ⟨r,hr,c,hc,hl,H⟩ := hf q (by
    rw [hc.small.last]
    intro i j h
    have hi : idx i < n := i.down.isLt
    have hj : idx j < n := j.down.isLt
    omega)
  have e := H A.b
  rw [hD,map_one,mul_one] at e
  dsimp only [coupledVal]
  rw [e]
  refine ⟨?_,fun hz ↦ ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg hr hc.1.le
  rw [hl (fun hr ↦ hz (by rw [hr,Complex.ofReal_zero,zero_mul]))]
  exact hc.2

variable {r : ℕ} {A : Anchor X S a} {D E : Anchor Y S b}
    {B : Fin (r+1) → Track K m} {P : Fin (r+1) → Film K m}

def curve (h : n ≤ m) (A : Anchor X S a) (D : Anchor Y S b)
    (B : Fin (r+1) → Track K m) (P : Fin (r+1) → Film K m)
    (g : Ambient K n) := coupledVal A.x D.x A.b D.b B P (a*g) (b*grow h g)

lemma curve_range (hs : Shaped h A D B P) (e : E.b = D.b) (ha : Adapted h A D E)
    (g : Ambient K n) (hg : Standard S g) :
    0 ≤ (curve h A E B P g).re ∧
      (curve h A E B P g ≠ 0 → Periodic.level g ∈ Set.Icc (-1:ℝ) 1) := by
  rw [curve,e]
  have H := Compare.transport P (ha g hg) A.pure D.pure hs.stable
  rcases H with H|⟨hl,H⟩
  · simp [H]
  rw [H,inf,grow_archPart]
  have hh := hs.small (Periodic.split K n g).1
  rw [level_add,level_add] at hl
  rw [add_left_cancel hl]
  exact hh

lemma curve_one (hs : Shaped h A D B P) (e : E.b = D.b) (ha : Adapted h A D E) :
    curve h A E B P 1 = 1 := by
  have ht := ha 1 (Standard.pure (by simp [Pure]))
  have hz : Shrink.inf (1 : Ambient K n) = 1 := by
    unfold Shrink.inf;rw [map_one]; exact map_one _
  simp only [hz,mul_one,map_one] at ht
  rcases ht with h₀ | ⟨_,ht⟩
  · exact False.elim (mul_ne_zero A.nonzero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr E.nonzero)
      (h₀ A.b E.b A.pure E.pure))
  rw [curve,mul_one,map_one,mul_one,e,←hs.exact_at_one,expansion,expansion]
  have hh (s u : Fin (r+1) → Variables K m) :=
    ht A.b _ A.pure (run_pure D.pure hs.stable s u)
  simp only [hh]

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

open Ascent.Nest AdditiveBox Rankin.Stages BUFM.Fourier Shrink
namespace Cross
variable {S : Set (Place K)} {m : ℕ} {h : n ≤ m} {p : Ix.{u} n}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}

open Angular
variable {r : ℕ} {A : Anchor X S a} {D E : Anchor Y S b}
    {B : Fin (r+1) → Track K m} {P : Fin (r+1) → Film K m}

lemma weight_formula (h : n ≤ m) (A : Anchor X S a) (E : Anchor Y S b)
    (W : Periodic.Window) (s : ℝ) (g : Ambient K n) :
    tilted h W a b A.b E.b B P A.x E.x s g =
      W.lifted (Periodic.level a + Periodic.level g - s) *
        ((Real.exp (excess n m * (Periodic.level a + Periodic.level g)):ℂ) * curve h A E B P g) := by
  simp only [tilted,incline,curve,coupledVal,mul_assoc]

lemma joint_tilted (h : n ≤ m) (W : Periodic.Window) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) : Continuous (Function.uncurry (tilted h W a b c d B P x y)) := by
  have hl : Continuous (fun z : ℝ × Ambient K n ↦ Periodic.level a + Periodic.level z.2) :=
    continuous_const.add (level_cont.comp continuous_snd)
  exact (((W.weight.1.comp (hl.sub continuous_fst)).mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul hl)))).mul
    ((wh_stage x).cont.comp (continuous_const.mul (continuous_snd.mul continuous_const)))).mul
    (Complex.continuous_conj.comp (((carrier_wh (V:=Variables K m) hy).response_cont B P d y).comp
    (continuous_const.mul ((continuous_grow h).comp continuous_snd))))

theorem localized (W : Periodic.Window) (hy : OnUnitarySpectrum Y)
    (hs : Shaped h A D B P) (e : E.b = D.b) (ha : Adapted h A D E) :
    Localized S (tilted h W a b A.b E.b B P A.x E.x) W (Periodic.level a) := by
  refine ⟨joint_tilted _ _ hy _ _,?_,?_⟩
  · refine ⟨Set.Icc (Periodic.level a-1) (Periodic.level a+1),isCompact_Icc,fun g hg ↦ ?_⟩
    have hh := curve_range hs e ha g hg
    refine ⟨_,?_,?_,fun s ↦ weight_formula h A E W s g⟩
    · rw [Complex.re_ofReal_mul]
      exact mul_nonneg (Real.exp_pos _).le hh.1
    intro h₀
    obtain ⟨hl,hu⟩ := hh.2 (right_ne_zero_of_mul h₀)
    constructor <;> linarith
  rw [weight_formula,curve_one hs e ha,mul_one,level_one,add_zero,sub_self,
    Periodic.Window.lifted,Complex.re_ofReal_mul,Complex.ofReal_re]
  exact mul_pos W.positive (Real.exp_pos _)

theorem lower_packet (X : ClassicalSpace K n) (Y : ClassicalSpace K m) (hm : n < m)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (S : Set (Place K)) (hS : S.Finite) (hz : Spherical X S) (hw : Spherical Y S) :
    Packet X Y S False := by
  have hd := dual_unitary hy
  have hX := unitary_admissible _ hx
  have hY := unitary_admissible _ hy
  have hL := unitary_admissible _ hd
  have hn : 0 < n := X.positive
  let p := Ascent.Cell.last.{u} hn le_rfl
  let j : Ix.{u} m := ⟨⟨n,hm⟩⟩
  have hp : idx p + 1 = n := Ascent.Cell.last_spec.{u} hn le_rfl
  have hj : idx j = n := rfl
  obtain ⟨a,b,hc⟩ := coupling S hm.le p hp
  obtain ⟨A₀⟩ := anchor hc.small.tuned hx hX hz
  obtain ⟨B₀⟩ := anchor hc.large hd hL hw.dual
  obtain ⟨L⟩ := anchor hc.large hy hY hw
  obtain ⟨A,hA⟩ := Shrink.normalize A₀
  obtain ⟨B,hB⟩ := Shrink.normalize B₀
  obtain ⟨D,e,_,ht⟩ := Cross.adapt hm hS hc A B
  obtain ⟨R,P,h,hR⟩ := Cross.shape hc hj hd A B hA hB
  let F := Ascent.fund K n
  let U : Rankin.Stages.Window (F.Q 1) := by
    rw [←F.J_final]
    exact F.cutJ 1 zero_lt_one hn
  let W := Periodic.standardWindow
  have hl := localized W hd h e ht
  have hf := mixed_fiber P W F U (A.seed hc.small.tuned) (L.seed hc.large) (D.seed hc.large)
    hc (Standard.pure A.pure) (Standard.pure D.pure) hj h.stable hR A.balanced
    hX hY hL hx hy hz hw
  have hh := (tilted_estimate P W F U hc hj h.stable hR hx hd A.balanced A.x D.x D.b).2
  exact Localized.packet F U hl hf hm.le
    ⟨fun _ ↦ norm_one,fun _ _ ↦ (one_mul _).symm⟩ hh (fun _ _ ↦ rfl)

end Cross

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
