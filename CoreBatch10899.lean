import CoreBatch10088
import CoreBatch10887
import CoreBatch10131
import CoreBatch10782
import CoreBatch10154
import CoreBatch10143
import JrAutoLLCSmoothTensor
import SPush
import CoreBatch00447
import CoreBatch10467
import CoreBatch10474
import CoreBatch10079
import CoreBatch10165
import CoreBatch10148


-- JApplicability
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {I : Type u} [Fintype I] [LinearOrder I]
  {D : I → Type u} [∀ i, Fintype (D i)] [∀ i, LinearOrder (D i)]
  [∀ i, Nonempty (D i)] {V : LocalSpace (panel b) ι}

theorem no_proper_cuspidal [Nontrivial I]
    {a : I → ℤ} {d : Blocks ι D} {s : ∀ i, LocalSpace (panel b) (D i)}
    (h : subquotient d a s V) : ¬ V.isCuspidal := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  rintro hc
  haveI := hc.1.nonzero
  obtain ⟨U,hU,p,hp,he⟩ := h
  exact normalized_excludes (r:=V.r) d (fun i ↦ (s i).compact) (fun i ↦ (s i).r)
    (panelVal b) a (CuspidalBlocks.normScale b) ULift.ringEquiv (placeTopology b)
    U hU p hp he (fun C _ ↦ hc.2 C.d)

theorem cusp_series_one (S : CuspidalSeries b ι)
    (h : subquotient S.blocks 0 S.reps V) (hc : V.isCuspidal) :
    Fintype.card S.indices = 1 := by
  haveI : Nonempty S.indices := ⟨S.blocks.tag (Classical.arbitrary ι)⟩
  rcases subsingleton_or_nontrivial S.indices with h₀|h₁
  · exact Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ ↦ Subsingleton.elim _ _⟩
  exact (no_proper_cuspidal h hc).elim

#print axioms cusp_series_one

end BUFM.LLC
end

end


-- JMatchedSeries
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

theorem positive_scale (b : Place F) :
    (normScale b (Multiplicative.ofAdd 2)).val =
      (Fintype.card (panel b).K : ULift.{u} ℂ) := by
  apply (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).injective
  rw [map_natCast,PlaceRing.size]
  change (sqrtNorm b ^ (2 : ℤ)).val = _
  rw [Units.val_zpow_eq_zpow_val,show (2:ℤ) = ↑(2:ℕ) from rfl,zpow_natCast]
  change ((Real.sqrt (Primes.norm b) : ℝ) : ℂ) ^ 2 = _
  rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

theorem fixed_source (h : V.simple) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    LocallyFixed V.r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  intro x
  obtain ⟨U,hU⟩ := h.smooth x
  filter_upwards [U.isOpen.mem_nhds U.one_mem] with g hg using hU g hg

def Matching : Prop :=
  ∃ e : T.indices ≃ S.indices, ∀ j,
    ∃ a : T.dims j ≃ S.dims (e j),
    ∃ q : (T.reps j).space ≃ₗ[ULift.{u} ℂ] (S.reps (e j)).space, ∀ g x,
      q ((T.reps j).r g x) = (S.reps (e j)).r (gl a (panel b).F g) (q x)

theorem match_embedding (h : V.simple)
    (hs : subquotient S.blocks 0 S.reps V) (ht : T.containsSpace V) :
    Matching S T := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  letI := h.nonzero
  obtain ⟨U,hU,p,hp,ep⟩ := hs
  obtain ⟨f,hf,ef⟩ := ht
  obtain ⟨M⟩ := Mackey.member_of_embedding (r:=translate (induced S.blocks 0 S.reps))
    (s:=V.r) (t:=induced T.blocks 0 T.reps) hU p hp ep f hf ef
  obtain ⟨σ,m,h⟩ := geometric_cusp S.blocks (fun i ↦ (S.reps i).compact)
    (fun i ↦ (S.reps i).r) (panelVal b) (normScale b)
    T.blocks (fun j ↦ (T.reps j).compact) (fun j ↦ (T.reps j).r)
    (placeTopology b) (positive_scale b) ULift.ringEquiv (panel_factors b)
    (fun i ↦ fixed_source (S.cusps i).1) (fun i C _ ↦ (S.cusps i).2 C.d)
    (fun i ↦ (S.cusps i).1.simple)
    (fun j ↦ fixed_source (T.cusps j).1) (fun j C _ ↦ (T.cusps j).2 C.d)
    (fun j ↦ (T.cusps j).1.simple) M
  exact ⟨m.perm,fun j ↦ ⟨m.basis j,h j⟩⟩

#print axioms match_embedding

end BUFM.LLC
end

end


-- JAssociation
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

open Jacquet.Parabolic.Blocks
variable {S T} {U : CuspidalSeries b ι}

theorem Matching.symm (h : Matching S T) : Matching T S := by
  obtain ⟨e,h⟩ := h
  refine ⟨e.symm,fun i ↦ ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Equiv.symm_apply_apply]
  obtain ⟨a,q,hq⟩ := h j
  refine ⟨a.symm,q.symm,fun g x ↦ ?_⟩
  apply q.injective
  rw [LinearEquiv.apply_symm_apply,hq,LinearEquiv.apply_symm_apply]
  change _ = (S.reps _).r (gl a _ ((gl a _).symm g)) x
  rw [MulEquiv.apply_symm_apply]

theorem Matching.trans (h : Matching S T) (h' : Matching T U) : Matching S U := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,h'⟩ := h'
  refine ⟨f.trans e,fun j ↦ ?_⟩
  obtain ⟨a,q,hq⟩ := h' j
  obtain ⟨c,p,hp⟩ := h (f j)
  refine ⟨a.trans c,q.trans p,fun g x ↦ ?_⟩
  exact (congrArg p (hq g x)).trans (hp (gl a _ g) (q x))

theorem match_series (h : V.simple) (hs : subquotient S.blocks 0 S.reps V)
    (ht : subquotient T.blocks 0 T.reps V) : Matching S T := by
  obtain ⟨U,hu⟩ := maximal_cuspidal b V h
  exact (match_embedding S U h hs hu).trans (match_embedding T U h ht hu).symm

theorem gl_scalar {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (a : I ≃ J) (z : (panel b).Fˣ) :
    gl a (panel b).F (scalarElement I _ z) = scalarElement J _ z := by
  apply Units.ext
  ext i j
  rw [PositiveBG.ChangeBasis.entry]
  change Matrix.scalar I z.val (a.symm i) (a.symm j) = Matrix.scalar J z.val i j
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Equiv.apply_eq_iff_eq]

theorem Matching.record (h : Matching S T) :
    ∃ e : T.indices ≃ S.indices,
      (∀ i, T.size i = S.size (e i)) ∧ ∀ i, T.chars i = S.chars (e i) := by
  obtain ⟨e,h⟩ := h
  refine ⟨e,fun i ↦ Fintype.card_congr (h i).choose,fun i ↦ ?_⟩
  obtain ⟨a,q,hq⟩ := h i
  apply MonoidHom.ext
  intro z
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (T.cusps i).1.nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : (T.reps i).space)
  have h := hq (scalarElement _ _ z) x
  rw [T.central _ z x,map_smul,gl_scalar a z,S.central _ z] at h
  exact ULift.ringEquiv.symm.injective (smul_left_injective _ (q.map_ne_zero_iff.mpr hx) h)

theorem associated (b : Place F) : associatedLists b := by
  intro ι _ _ _ V h S T hs ht
  exact (match_series h ht hs).record

theorem local_induction (b : Place F) : LocalInduction b :=
  ⟨maximal_cuspidal b,associated b,smooth_transitivity b⟩

def local_support (b : Place F) : SupportTable b := (local_induction b).table

#print axioms local_induction
#print axioms local_support
#print axioms match_series
#print axioms associated

end BUFM.LLC
end

end


-- JLength
section






set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

open Jacquet.Parabolic.Blocks Jacquet
namespace Layers

theorem induced_simple : Factors.Simple (induced S.blocks 0 S.reps) := by
  intro U hU
  apply (LocalLanglands.Journal.Exterior.irreducibleSmooth_of_simple S.reps
    (fun i ↦ (S.cusps i).1)).2.2 U
  intro g x hx
  have h := hU (S.blocks.put (panel b) g) x hx
  simp only [LocalSpace.induced,tensor,MonoidHom.coe_mk,OneHom.coe_mk,
    LinearMap.smul_apply,S.blocks.project_put] at h
  exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).mp h

def level (A : Submodule (ULift.{u} ℂ) S.model.space) : ℕ :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  count (t:=induced S.blocks 0 S.reps) A

theorem level_bound (A : Submodule (ULift.{u} ℂ) S.model.space) :
    level S A ≤ Fintype.card (Key ι) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  exact count_bound (t:=induced S.blocks 0 S.reps) A

theorem growth (A C : Submodule (ULift.{u} ℂ) S.model.space)
    (hA : Stable S.model.r A) (hC : Stable S.model.r C) (hAC : A < C) :
    level S A < level S C := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  let t := induced S.blocks 0 S.reps
  obtain ⟨W,aw,mw,v,hv,h₁,h₂,M,h₃,h₄⟩ := interval (induction_fixed t) hA hC hAC
  let V : LocalSpace (panel b) ι := ⟨W,v⟩
  have h : V.simple := ⟨hv,h₁.open_fix,h₂⟩
  obtain ⟨T,f,hf,ef⟩ := maximal_cuspidal b V h
  let τ := induced T.blocks 0 T.reps
  obtain ⟨N,hker,he⟩ := Mackey.to_cell (t:=τ) M f hf ef
  let L := fun i ↦ (T.reps i).compact
  let s := fun i ↦ (T.reps i).r
  have ht : LocallyFixed τ := tensor_fixed T.blocks L s (panelVal b) 0 (normScale b)
    (placeTopology b) (fun j ↦ fixed_source (T.cusps j).1)
  have hu : ∀ x ∈ radicalIn T.blocks (panel b), τ x = 1 :=
    fun g hg ↦ tensor_on_radical T.blocks L s (panelVal b) 0 (normScale b) ⟨g.val,hg⟩
  have hd : ∀ j : T.indices, ∀ R : Set (T.dims j), ProperSet R →
      Delta (τ.comp (T.blocks.insert (panel b) j)) (radical R (panel b).F) = ⊤ := by
    intro j R hR
    rw [delta_comp]
    exact split_blocks T.blocks L s (panelVal b) 0 (normScale b) _ hR
      (fun D _ ↦ (T.cusps j).2 D.d) (fun x hx ↦ ⟨x,hx,rfl⟩)
  obtain ⟨k,hk,hn⟩ := separation S.blocks (fun i ↦ (S.reps i).compact)
    (fun i ↦ (S.reps i).r) (panelVal b) 0 (normScale b) T.blocks
    ULift.ringEquiv (placeTopology b) (panel_factors b)
    (fun i ↦ fixed_source (S.cusps i).1) (fun i D _ ↦ (S.cusps i).2 D.d)
    (induced_simple S) ht hu hd N
  apply count_lt (t:=t) hAC.le
  rw [he] at hk
  exact ⟨k,test_mono h₄ hk,fun h ↦ hn (test_mono (h₃.trans hker) h)⟩

#print axioms growth
end Layers

end BUFM.LLC
end

end


-- SCuspMember
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

namespace LocalJacquet

theorem match_parabolic (hs : subquotient S.blocks 0 S.reps V)
    (M : Member (V.r.comp (T.blocks.group (panel b)).subtype) (induced T.blocks 0 T.reps)) :
    Matching S T := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  obtain ⟨U,hU,p,hp,ep⟩ := hs
  let N := M.pre (r:=translate (induced S.blocks 0 S.reps)) hU p hp ep
  obtain ⟨σ,m,h⟩ := geometric_cusp S.blocks (fun i ↦ (S.reps i).compact)
    (fun i ↦ (S.reps i).r) (panelVal b) (normScale b)
    T.blocks (fun j ↦ (T.reps j).compact) (fun j ↦ (T.reps j).r)
    (placeTopology b) (positive_scale b) ULift.ringEquiv (panel_factors b)
    (fun i ↦ fixed_source (S.cusps i).1) (fun i C _ ↦ (S.cusps i).2 C.d)
    (fun i ↦ (S.cusps i).1.simple)
    (fun j ↦ fixed_source (T.cusps j).1) (fun j C _ ↦ (T.cusps j).2 C.d)
    (fun j ↦ (T.cusps j).1.simple) N
  exact ⟨m.perm,fun j ↦ ⟨m.basis j,h j⟩⟩

end LocalJacquet

end BUFM.LLC
end

end


-- JReached
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

open Jacquet Jacquet.Parabolic.Blocks
namespace Layers
variable {I : Type u} [LinearOrder I] [Fintype I] {D : I → Type u}
    [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (d : Blocks ι D) (a : I → ℤ) (r : ∀ i, LocalSpace (panel b) (D i))

theorem nice (hr : ∀ i, (r i).simple) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    Graded (translate (induced d a r)) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  choose T hT using fun i ↦ maximal_cuspidal b (r i) (hr i)
  choose f hf he using fun i ↦ (T i).twisted_injection (hT i) (a i)
  let t := fun i ↦ ((T i).twist (a i)).model
  obtain ⟨Z,e,p,_,_,hp⟩ := smooth_transitivity b d (fun i ↦ (T i).twist (a i))
  have hs : Graded Z.model.r := ⟨level Z,growth Z⟩
  have hu := hs.of_injection p.toLinearMap p.injective hp
  have h (g : d.group (panel b)) (x) :
      PiTensorProduct.map f (induced d a r g x) =
        induced d 0 t g (PiTensorProduct.map f x) := by
    rw [← separate_shifts d r a g x]
    let c := (normScale b (d.normalize (panel b) (panelVal b) 0 g)).val
    let u : ∀ i, Module.End (ULift.{u} ℂ) (r i).space :=
      fun i ↦ ((r i).shifted (a i)).r (d.project (panel b) i g)
    let v := fun i ↦ (t i).r (d.project (panel b) i g)
    change PiTensorProduct.map f (c • PiTensorProduct.map u x) =
      c • PiTensorProduct.map v (PiTensorProduct.map f x)
    rw [map_smul]
    exact congrArg (c • ·) (tensor_intertwining f u v (fun i ↦ he i _) x)
  exact hu.of_injection (injectSections _ h) (injectSections_injective _ h (injective_tensor f hf))
    (injectSections_equivariant _ h)

#print axioms nice

end Layers

end BUFM.LLC
end

end


-- JFullLength
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

namespace Layers
open Jacquet Jacquet.Factors Filter Topology
variable {A C : Submodule K V}

theorem series (h : Graded r) :
    ∃ n, ∃ Z : StableSeries r n, ∀ i : Fin n, Jump r (Z.step i.castSucc) (Z.step i.succ) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,U,h₀,hn,hU,hM,hJ⟩ := chain m hm (C:=⊤) (fun _ _ _ ↦ trivial)
  exact ⟨n,⟨fun i ↦ U i.val,fun i ↦ hU _,fun _ _ h ↦ hM h,h₀,hn⟩,fun i ↦ hJ i.val i.isLt⟩

end Layers

open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

open Jacquet Jacquet.Parabolic.Blocks
namespace Layers
variable {I : Type u} [LinearOrder I] [Fintype I] {D : I → Type u}
    [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (d : Blocks ι D) (a : I → ℤ) (r : ∀ i, LocalSpace (panel b) (D i))

theorem finite_length (hr : ∀ i, (r i).simple) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    ∃ (k : ℕ) (Z : StableSeries (translate (induced d a r)) k)
      (W : Fin k → LocalSpace (panel b) ι),
      (∀ i, (W i).simple) ∧ ∀ i, Z.layer i (W i).r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨k,Z,hZ⟩ := series (nice d a r hr)
  have h (i : Fin k) : Maximal (fun B ↦
      Factors.Stable (Z.stable i.succ).subaction B ∧ B ≠ ⊤) (Z.lower i) :=
    (hZ i).maximal (Z.stable i.castSucc) (Z.stable i.succ)
  let W (i : Fin k) : LocalSpace (panel b) ι :=
    ⟨_,quotient (h i).1.1⟩
  refine ⟨k,Z,W,fun i ↦ ?_,fun i ↦ ⟨LinearEquiv.refl _ _,fun g x ↦ rfl⟩⟩
  exact ⟨proper (h i).1.2,(smooth_layer (induction_fixed _) (Z.stable i.succ) _
    (h i).1.1).open_fix,quotient_simple (h i)⟩

#print axioms finite_length
end Layers

end BUFM.LLC
end

end


-- SRows
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Reduction Primes PositiveBG PlaceRing
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FullComponents.LocalFactors.LocalSupport LocalSpace Jacquet.Parabolic
open PositiveBG.ChangeBasis Jacquet.Factors Filter Topology CuspidalBlocks
open SinglePlace.BaseChange.Satake.Cuspidal
variable {F : Type u} [Field F] [NumberField F] {b : Place F}
  {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {V : LocalSpace (panel b) ι} (S T : CuspidalSeries b ι)

open Jacquet Jacquet.Parabolic.Blocks Control Control.Steinberg
namespace LocalJacquet.Binary
variable {A : Set ι} {X Y : Type u} [AddCommGroup X] [Module (ULift.{u} ℂ) X]
  [AddCommGroup Y] [Module (ULift.{u} ℂ) Y]
  {t : Grp A (panel b).F →* End (ULift.{u} ℂ) X} {x : X}

def rows (t : Grp A (panel b).F →* End (ULift.{u} ℂ) X) (x : X) (i : Side.{u}) :
    LocalSpace (panel b) (coord A i) := ⟨_,component t x i⟩

theorem rows_simple
    (ht : letI := (placeTopology b).top; letI := (placeTopology b).ring; LocallyFixed t)
    (hx : x ≠ 0) (ha : ∀ i, ProductFactor.Absolute (component t x i)) (i : Side.{u}) :
    (rows t x i).simple := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  have h := Slot.local_action (D:=coord A) (P:=panel b) (placeTopology b)
    (both_fixed (placeTopology b) ht) i
  refine ⟨⟨origin _ _ _,0,origin_ne (both t) hx i⟩,?_,(ha i).simple⟩
  apply LocallyFixed.open_fix
  intro z
  filter_upwards [h z.val] with g hg
  exact Subtype.ext hg

theorem rows_member (hc : ProperCut A) (M : Member (levi A V.r) t)
    (ht : Simple t) (hx : x ≠ 0) (ha : ∀ i, ProductFactor.Absolute (component t x i)) :
    Nonempty (Member (V.r.comp ((pair hc).group (panel b)).subtype)
      (induced (pair hc) (adjust A) (rows t x))) := by
  letI := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  exact realized (panelVal b) hc (normScale b) (fun i ↦ (rows t x i).compact)
    (fun i ↦ (rows t x i).r) M ht hx ha (fun i ↦ LinearEquiv.refl _ _) (fun _ _ _ ↦ rfl)

end LocalJacquet.Binary
end BUFM.LLC
end

end


-- ZReverse
section





set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual

theorem point (hr : LocallyFixed r) (hL : Mackey.Chunk ⊤ L) (hA : Stable r A)
    {v} (hv : v ∉ A) : ∃ f : vectors r, f.val v ≠ 0 ∧ ∀ y ∈ A, f.val y = 0 := by
  obtain ⟨J,hJ⟩ := hr.open_fix v
  let H := L ⊓ J.toSubgroup
  have ho : IsOpen (H : Set G) := (Mackey.Patches.global_open hL).inter J.isOpen
  have hc : IsCompact (H : Set G) := hL.compact.inter_right J.isClosed
  obtain ⟨f,hf,hz,he⟩ := dual_separate (hr.compact _ hc) hA hv (fun g hg ↦ hJ g hg.2)
  have hm : f ∈ vectors r := by
    change ∀ᶠ g in 𝓝 (1:G), full r g f = f
    filter_upwards [ho.mem_nhds (H.one_mem)] with g hg
    exact LinearMap.ext fun x ↦ he _ (H.inv_mem hg) x
  exact ⟨⟨f,hm⟩,hf,hz⟩

def smoothAgainst (θ : G ≃* G) (r : G →* End K V) : G →* End K (vectors r) :=
  (action r).comp θ.toMonoidHom

theorem smooth_smoothAgainst (r : G →* End K V) (hc : Continuous θ) :
    LocallyFixed (F:=K) (V:=vectors r) (H:=G) (smoothAgainst θ r) := by
  have h : LocallyFixed (F:=K) (V:=vectors r) (H:=G) (action r) := by
    intro x
    filter_upwards [x.prop] with g hg using Subtype.ext hg
  exact h.pull θ.toMonoidHom hc

theorem reversed_member (hr : LocallyFixed r) (hL : Mackey.Chunk ⊤ L)
    (hc : Continuous θ) (ht : Simple t) (hs : SmoothTranspose θ t)
    (M : Member r t) : Nonempty (Member (V:=vectors r) (smoothAgainst θ r) t) := by
  let D : Perfect (V:=vectors r) θ (smoothAgainst θ r) r := {
    f := (vectors r).subtype
    left := fun v hv ↦ by
      by_contra! hh
      exact hv (Subtype.ext (LinearMap.ext hh))
    right := fun w hw ↦ by
      obtain ⟨f,hf,_⟩ := point hr hL (A:=⊥)
        (fun g x hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx,map_zero]) hw
      exact ⟨f,hf⟩
    law := fun g v w ↦ by
      change v.val (r (θ g)⁻¹ (r (θ g) w)) = v.val w
      rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] }
  have ha : Stage r M.kernel M.A t :=
    ⟨M.p,surj M ht,fun _ hx ↦ ⟨fun h ↦ ⟨hx,h⟩,fun h ↦ h.2⟩,M.law⟩
  have he : ann D M.A < ann D M.kernel := by
    refine ⟨ann_anti _ M.kernel_lt.le,fun hh ↦ ?_⟩
    obtain ⟨v,hv,hn⟩ := SetLike.exists_of_lt M.kernel_lt
    obtain ⟨f,hf,he⟩ := point hr hL M.kernel_stable hn
    exact hf (hh (show f ∈ ann D M.kernel from he) v hv)
  obtain ⟨p,hp,hk,hg⟩ := reverse_stage D M.kernel_stable M.stable ha he
    (smooth_smoothAgainst _ hc) ht hs
  obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt he
  exact ⟨⟨_,ann_stable D M.kernel_stable,p,hg,⟨x,hx,fun h ↦ hn ((hk x hx).mp h)⟩,
    fun _ _ ↦ trivial⟩⟩

end Layers
end BUFM.LLC
end

end


-- ZQuotient
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual

variable {P : Set G}

theorem quotient_of_compact (e : K ≃+* ℂ) (hr : LocallyFixed r) (hL : Mackey.Chunk ⊤ L)
    (hz : ∀ z ∈ P, ∀ g, Commute z g) (he : ∀ z ∈ P, ∀ x, r z x = x)
    (hi : Function.Involutive θ) (hc : Continuous θ) (hP : ∀ z ∈ P, θ z = z⁻¹)
    (ht : Simple t) (hs : SmoothTranspose θ t)
    (hf : CompactCoeffs P t) (M : Member r t) :
    ∃ p : V →ₗ[K] Z, (∀ g x, p (r g x) = t g (p x)) ∧ ∃ x, p x ≠ 0 := by
  obtain ⟨N⟩ := reversed_member hr hL hc ht hs M
  have hm (z) (h : z ∈ P) (x : vectors r) : smoothAgainst θ r z x = x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change x.val (r (θ z)⁻¹ v) = x.val v
    rw [hP z h,inv_inv,he _ h]
  obtain ⟨a,ha,z,hz'⟩ := compact_lift e (smooth_smoothAgainst _ hc) hL hz hm hf N (surj N ht)
  let B := ((vectors r).subtype.comp a).flip
  have hB (g : G) (v : V) (w : Z) : B (r g v) (t (θ g) w) = B v w := by
    change (a (t (θ g) w)).val (r g v) = (a w).val v
    rw [ha]
    change (a w).val (r (θ (θ g))⁻¹ (r g v)) = (a w).val v
    rw [hi,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  obtain ⟨p,hp,hg⟩ := hs hr B hB
  refine ⟨p,hg,?_⟩
  by_contra! h
  exact hz' (Subtype.ext (LinearMap.ext (fun v ↦ LinearMap.congr_fun ((hp v).mp (h v)) z)))

end Layers
end BUFM.LLC
end

end


-- ZWeight
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

def weight (d : G →* Kˣ) (r : G →* End K V) : G →* End K V where
  toFun g := (d g : K) • r g
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [map_mul,Units.val_mul,End.mul_apply,LinearMap.smul_apply,map_smul,mul_smul]
    exact smul_comm _ _ _

theorem weight_eq (d : G →* Kˣ) (g) (x : V) : weight d r g x = (d g : K) • r g x := rfl

theorem unweight (d : G →* Kˣ) (r : G →* End K V) : weight d⁻¹ (weight d r) = r := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  simp only [weight_eq,MonoidHom.inv_apply,← mul_smul,← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_smul]

theorem Depth.weighted (d : G →* Kˣ) (h : Depth r t A n) :
    Depth (weight d r) (weight d t) A n := by
  induction h with
  | zero => exact .zero _
  | next M hm _ ih =>
    refine .next ⟨M.A,?_,M.p,?_,M.ne,M.prop⟩ hm ih
    · exact fun g x hx ↦ M.A.smul_mem _ (M.stable g x hx)
    intro g x hx
    rw [weight_eq,weight_eq,map_smul,M.law _ _ hx]

theorem Measured.weighted (d : G →* Kˣ) (h : Measured r t) :
    Measured (weight d r) (weight d t) := by
  obtain ⟨n,h,hn⟩ := h
  refine ⟨n,h.weighted d,fun h' ↦ hn ?_⟩
  simpa only [unweight] using h'.weighted d⁻¹

theorem simple_weight (d : G →* Kˣ) (ht : Simple t) : Simple (weight d t) := by
  intro B h
  refine ht _ ?_
  intro g y hy
  have hh := h g y hy
  rwa [weight_eq,Submodule.smul_mem_iff _ (Units.ne_zero _)] at hh

theorem smooth_weight {d : G →* Kˣ} (hd : ∀ᶠ g in 𝓝 (1:G), d g = 1)
    (ht : LocallyFixed t) : LocallyFixed (weight d t) := by
  intro x
  filter_upwards [hd,ht x] with g hg hx
  rw [weight_eq,hg,hx,Units.val_one,one_smul]

theorem transpose_weight {d : G →* Kˣ} (hd : ∀ᶠ g in 𝓝 (1:G), d g = 1)
    (he : ∀ g, d (θ g) = (d g)⁻¹)
    (h : SmoothTranspose θ t) : SmoothTranspose θ (weight d t) := by
  intro X _ _ q hq B hB
  have hq' : LocallyFixed (weight d⁻¹ q) := smooth_weight
    (by filter_upwards [hd] with g hg; simp [hg]) hq
  have hB' (g) (x) (z) : B (weight d⁻¹ q g x) (t (θ g) z) = B x z := by
    simpa only [weight_eq,he,MonoidHom.inv_apply,map_smul,LinearMap.smul_apply]
      using hB g x z
  obtain ⟨p,hp,hg⟩ := h hq' B hB'
  refine ⟨p,hp,fun g x ↦ ?_⟩
  have hh := hg g x
  rw [weight_eq,map_smul,MonoidHom.inv_apply] at hh
  rw [weight_eq,← hh,← mul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]

theorem compact_weight {d : G →* Kˣ} (hd : ∀ᶠ g in 𝓝 (1:G), d g = 1)
    {P : Set G} (h : CompactCoeffs P t) : CompactCoeffs P (weight d t) := by
  intro f hf z
  have hh : ∀ᶠ g in 𝓝 (1:G), ∀ z, f (t g z) = f z := by
    filter_upwards [hf,hd] with g hg he
    simpa only [weight_eq,he,Units.val_one,one_smul] using hg
  obtain ⟨D,hD,he⟩ := h f hh z
  refine ⟨D,hD,fun g hg ↦ he g (fun hz ↦ hg ?_)⟩
  dsimp only at hz ⊢
  rw [weight_eq,map_smul,hz,smul_zero]

end Layers
end BUFM.LLC
end

end


-- ZMeasured
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

variable {I : Type v} [Fintype I] {z : I → G} {P : Set G} {d : G →* Kˣ}

theorem Measured.surjection (h : Measured r t)
    (e : K ≃+* ℂ) (hr : LocallyFixed r) (hL : Mackey.Chunk ⊤ L)
    (hz : ∀ p ∈ P, ∀ g, Commute p g)
    (hm : ∀ i, z i ∈ P)
    (hp : P ⊆ Subgroup.closure (Set.range z))
    (hi : Function.Involutive θ) (hc : Continuous θ) (hP : ∀ p ∈ P, θ p = p⁻¹)
    (ht : Simple t) (hs : SmoothTranspose θ t) (hf : CompactCoeffs P t)
    (hd : ∀ᶠ g in 𝓝 (1:G), d g = 1)
    (he : ∀ g, d (θ g) = (d g)⁻¹)
    (ha : ∀ i y, (d (z i) : K) • t (z i) y = y) :
    ∃ p : V →ₗ[K] Z, (∀ g x, p (r g x) = t g (p x)) ∧ ∃ x, p x ≠ 0 := by
  have ha' (i : I) (y : Z) : weight d t (z i) y = (1:K) • y :=
    (ha _ _).trans (one_smul K y).symm
  obtain ⟨Y,_,_,s,p,hp',hg,hh,hy⟩ := (h.weighted d).finite
    (fun i g ↦ (hz _ (hm i) g).symm) ha' Finset.univ
  have hm' : Subgroup.closure (Set.range z) ≤ s.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact LinearMap.ext fun x ↦ (hy i (Finset.mem_univ _) x).trans (one_smul K _)
  have hY : LocallyFixed s := by
    intro x
    obtain ⟨v,rfl⟩ := hp' x
    filter_upwards [smooth_weight hd hr v] with g hv
    rw [← hg,hv]
  obtain ⟨M⟩ := hh.member
  obtain ⟨q,hq,y,hq'⟩ := quotient_of_compact e hY hL hz
    (fun t ht v ↦ by rw [MonoidHom.mem_ker.mp (hm' (hp ht)),End.one_apply])
    hi hc hP (simple_weight d ht) (transpose_weight hd he hs) (compact_weight hd hf) M
  obtain ⟨x,rfl⟩ := hp' y
  refine ⟨q.comp p,fun g v ↦ ?_,x,hq'⟩
  have h' := congrArg q (hg g v)
  rw [hq,weight_eq,weight_eq,map_smul,map_smul] at h'
  exact smul_right_injective _ (Units.ne_zero _) h'

end Layers
end BUFM.LLC
end

end


-- ZAdmit
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

def Admissible (t : G →* End K Z) :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional K (FixSpace (t.comp U.subtype))

theorem admit_small [NonarchimedeanGroup G] {B : Subgroup G}
    {q : B →* End K Z} (h : Admissible (translate q)) : Admissible q := by
  intro U hu
  have hh : ∀ᶠ b in 𝓝 (1:B), b ∈ U := hu.mem_nhds U.one_mem
  rw [nhds_subtype,eventually_comap] at hh
  obtain ⟨J,hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _ hh
  let p : smoothVectors q →ₗ[K] Z := (LinearMap.proj 1).comp (smoothVectors q).subtype
  haveI := h J.toSubgroup J.isOpen
  have hle : FixSpace (q.comp U.subtype) ≤
      (FixSpace ((translate q).comp J.toSubgroup.subtype)).map p := by
    intro y hy
    obtain ⟨x,hx,hf,_⟩ := Mackey.Patches.has_tile (a:=1) (v:=y) (t:=q) J.isOpen
      (fun b hb ↦ hy ⟨b,hJ (show b.val ∈ J from by simpa using hb) b rfl⟩)
    exact ⟨x,fun j ↦ hf _ j.prop,hx⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

theorem admit_push {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {π : H →* G} (hp : Continuous π) {d : H →* Kˣ}
    (hd : ∀ᶠ g in 𝓝 (1:H), d g = 1)
    (h : Admissible (weight d (t.comp π))) : Admissible t := by
  intro U hu
  let J := d.ker ⊓ U.comap π
  have hj : IsOpen (J : Set H) :=
    (d.ker.isOpen_of_mem_nhds hd).inter (hu.preimage hp)
  haveI := h J hj
  have hle : FixSpace (t.comp U.subtype) ≤ FixSpace ((weight d (t.comp π)).comp J.subtype) := by
    intro x hx j
    change (d j.val : K) • t (π j.val) x = x
    rw [MonoidHom.mem_ker.mp j.prop.1,Units.val_one,one_smul]
    exact hx ⟨_,j.prop.2⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

end Layers
end BUFM.LLC
end

end


-- ZReduction
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {π : G →* H} {ι : H →* G} {q : H →* End K Z} {d : G →* Kˣ}

theorem descend_measured (hr : LocallyFixed r)
    (hp : Function.RightInverse ι π) (hc : Continuous ι)
    (hu : Elliptic π.ker) (hd : ∀ᶠ g in 𝓝 (1:G), d g = 1)
    (h : Measured r (weight d (q.comp π)))
    (hq : ∀ {Y : Type u} [AddCommGroup Y] [Module K Y] {s : H →* End K Y},
      LocallyFixed s → Measured s q →
      ∃ p : Y →ₗ[K] Z, (∀ g x, p (s g x) = q g (p x)) ∧ ∃ x, p x ≠ 0) :
    ∃ p : V →ₗ[K] Z, (∀ g x, p (r g x) = weight d (q.comp π) g (p x)) ∧ ∃ x, p x ≠ 0 := by
  let a := weight d⁻¹ r
  have ha : LocallyFixed a := smooth_weight (by filter_upwards [hd] with g hg; simp [hg]) hr
  have hh : Measured a (q.comp π) := by simpa only [unweight] using h.weighted d⁻¹
  let D := Delta a π.ker
  have hD : Stable a D := by
    intro g x hx
    exact delta_norm (fun _ hy ↦ Subgroup.Normal.conj_mem
      (inferInstance : π.ker.Normal) _ hy _) hx
  let b := Factors.quotient hD
  let s := b.comp ι
  have hb (g x) : D.mkQ (a g x) = b g (D.mkQ x) := rfl
  have he : b = s.comp π := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    let u := g * (ι (π g))⁻¹
    have hu' : u ∈ π.ker := by
      simp only [MonoidHom.mem_ker,u,map_mul,map_inv,hp (π g),mul_inv_cancel]
    change b g (D.mkQ x) = b (ι (π g)) (D.mkQ x)
    rw [← hb,← hb,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    simpa only [u,← End.mul_apply,← map_mul,inv_mul_cancel_right] using
      diff a hu' (a (ι (π g)) x)
  have hs : LocallyFixed s := by
    intro y
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    filter_upwards [(ha.pull ι hc) x] with g hg
    exact congrArg D.mkQ hg
  have hm : Measured s q := by
    obtain ⟨n,hn⟩ := hh
    have hq' (u) (hu' : u ∈ π.ker) : (q.comp π) u = 1 := by
      rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hu',map_one]
    have hv := (exact_delta (A:=⊤) D.mkQ (fun g x _ ↦ hb g x)
      (fun _ _ _ ↦ trivial) hu ha hq' (by rw [Submodule.ker_mkQ])).mp hn
    rw [Submodule.map_top,LinearMap.range_eq_top.mpr D.mkQ_surjective,he] at hv
    exact ⟨n,(exact_pull π hp.surjective).mp hv⟩
  obtain ⟨p,hl,y,hy⟩ := hq hs hm
  obtain ⟨x,rfl⟩ := D.mkQ_surjective y
  refine ⟨p.comp D.mkQ,fun g v ↦ ?_,x,hy⟩
  have h' := congrArg p (hb g v)
  change p (D.mkQ (weight d⁻¹ r g v)) = p (b g (D.mkQ v)) at h'
  rw [weight_eq,map_smul,map_smul,he,MonoidHom.comp_apply,hl] at h'
  rw [weight_eq,LinearMap.comp_apply,LinearMap.comp_apply,MonoidHom.comp_apply,← h',
    MonoidHom.inv_apply,← mul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]

end Layers
end BUFM.LLC
end

end


-- ZInduce
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

variable {B : Subgroup G} {a : B →* End K Z}

theorem inject_if_simple (hr : Simple r) {p : V →ₗ[K] Z}
    (hp : ∀ g v, p (r g v) = t g (p v)) {x : V} (hx : p x ≠ 0) :
    Function.Injective p := by
  have hs : Stable r (LinearMap.ker p) := by
    intro g y hy
    rw [LinearMap.mem_ker,hp,LinearMap.mem_ker.mp hy,map_zero]
  apply LinearMap.ker_eq_bot.mp
  exact (hr _ hs).resolve_right fun h ↦ hx (LinearMap.mem_ker.mp (by rw [h]; trivial))

def reciprocity (hr : LocallyFixed r) (p : V →ₗ[K] Z)
    (hp : ∀ b : B, ∀ x, p (r b.val x) = a b (p x)) :
    V →ₗ[K] smoothVectors a where
  toFun x := ⟨fun g ↦ p (r g x),by
    constructor
    · intro b g
      dsimp only
      rw [map_mul,End.mul_apply,hp]
    filter_upwards [hr x] with h hh g
    rw [map_mul,End.mul_apply,hh]⟩
  map_add' x y := Subtype.ext (funext fun g ↦ by
    change p (r g (x+y)) = p (r g x) + p (r g y)
    rw [map_add,map_add])
  map_smul' c x := Subtype.ext (funext fun g ↦ by
    change p (r g (c • x)) = c • p (r g x)
    rw [map_smul,map_smul])

theorem frobenius_inject (hr : LocallyFixed r) (hs : Simple r) (p : V →ₗ[K] Z)
    (hp : ∀ b : B, ∀ x, p (r b.val x) = a b (p x)) {x} (hx : p x ≠ 0) :
    ∃ f : V →ₗ[K] smoothVectors a, Function.Injective f ∧
      ∀ g v, f (r g v) = translate a g (f v) := by
  let f := reciprocity hr p hp
  have he (g : G) (v : V) : f (r g v) = translate a g (f v) := by
    apply Subtype.ext
    funext h
    change p (r h (r g v)) = p (r (h*g) v)
    rw [map_mul,End.mul_apply]
  refine ⟨f,inject_if_simple hs he (x:=x) (fun h ↦ hx ?_),he⟩
  have hh : p (r 1 x) = 0 := congrFun (congrArg Subtype.val h) 1
  rwa [map_one,End.one_apply] at hh

end Layers
end BUFM.LLC
end

end


-- WWeil
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
open Matrix Reduction Primes PositiveBG PlaceRing LocalWeil
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
variable {F : Type u} [Field F] [NumberField F] {z : Frobenius F}
  {R₁ : ReciprocitySystem.{u}} (R₀ : LocalWeil.Reciprocity R₁)

def root (z : Frobenius F) : group z →* ℂˣ := (LocalWD.weight R₀ z 2)⁻¹

theorem root_i (x : inertia z.w) : root R₀ z (LocalWeil.incl z x) = 1 := by
  rw [root,MonoidHom.inv_apply,weight_inertia,inv_one]

theorem root_f : (root R₀ z (frob z)).val ^ 2 = (Primes.norm z.v : ℂ) := by
  rw [root,MonoidHom.inv_apply,weight_on_frob,inv_inv,factor_square]
  simp

theorem root_sq (g : group z) :
    (root R₀ z g).val ^ 2 = (Primes.norm z.v : ℂ) ^ (-exponentAt R₀ z g) := by
  change ((LocalWD.factor z.v 2 ^ exponentAt R₀ z g)⁻¹).val ^ 2 = _
  rw [half_square,LocalWD.factor_square]
  simp

def wd (D : Parameter z n) : Pair (group z) := from_matrix D.r D.N

abbrev Ordinary (z : Frobenius F) := Good (LocalWeil.incl z) (frob z)⁻¹

theorem wd_label {D E : Parameter z n} : (wd D).code = (wd E).code ↔ D.label = E.label :=
  same_matrix.trans Parameter.same_label.symm

theorem wd_good {D : Parameter z n} (h : D.FrobeniusSemisimple) :
    Ordinary z (wd D).toRep :=
  ⟨D.lc.comp (linearize n),h⟩

theorem wd_cov (D : Parameter z n) : covariance (wd D).r (wd D).N (root R₀ z) := by
  apply PositiveBG.DeligneSL.Chains.conjugates
  intro g
  rw [root_sq]
  exact D.conjugation R₀ g

theorem wd_nil (D : Parameter z n) (hn : 0 < n) : (wd D).N ^ n = 0 := by
  change toLinAlgEquiv' D.N ^ n = 0
  rw [← map_pow,D.nil hn,map_zero]

theorem wd_split {D : Parameter z n} (h : D.FrobeniusSemisimple) :
    split (wd D).r :=
  split_on_image (linearize n) D.r (LocalWeil.incl z) (frob z)⁻¹ conjugate_inertia generated
    D.finite_inertia h

theorem wd_realize (A : Pair (group z)) (h : A.dim = n) (ha : Ordinary z A.toRep)
    (hc : covariance A.r A.N (root R₀ z)) :
    ∃ D : Parameter z n, D.FrobeniusSemisimple ∧ A.code = (wd D).code := by
  let e := framed A h
  let r := matrix_action (A:=A) e
  let N := matrix_mon (A:=A) e
  have hi (x) : Commute (r (LocalWeil.incl z x)).val N := by
    have ht := matrix_cov (A:=A) e hc (LocalWeil.incl z x)
    rw [root_i,Units.val_one,one_pow,one_smul] at ht
    exact ht
  have hf : (r (frob z)).val * N * (r (frob z))⁻¹.val = (Primes.norm z.v : ℂ) • N := by
    have ht : (r (frob z)).val * N = (Primes.norm z.v : ℂ) • (N * (r (frob z)).val) := by
      rw [← root_f R₀]
      exact matrix_cov (A:=A) e hc _
    rw [ht,Matrix.smul_mul,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
  let D : Parameter z n := ⟨r,matrix_lc (A:=A) e ha,N,hi,hf⟩
  have u : Pair.Iso A (wd D) := frame_iso A e
  exact ⟨D,(ha.iso u.toIso).ss,Pair.code_iff.mpr ⟨u⟩⟩

theorem ord_split {A : Rep (group z)} (h : Ordinary z A) : split A.r := by
  let a : Pair (group z) := ⟨A,0⟩
  let e := framed a (n:=A.dim) rfl
  letI : CompactSpace (inertia z.w) := compact_inertia _
  have h₁ := matrix_lc (A:=a) e h
  have h₂ := (h.iso (frame_iso a e).toIso).ss
  have hs : split (from_matrix (matrix_action (A:=a) e) (matrix_mon (A:=a) e)).r :=
    split_on_image (linearize A.dim) _ (LocalWeil.incl z) (frob z)⁻¹ conjugate_inertia generated
      h₁.range_finite h₂
  let w := (frame_iso a e).toIso
  intro U hu
  obtain ⟨Q,hq,hc⟩ := hs (U.map w.e.toLinearMap) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hu g _ hx,w.law g x⟩)
  refine ⟨Q.comap w.e.toLinearMap,fun g x hx ↦ ?_,?_⟩
  · change w.e (A.r g x) ∈ Q
    rw [w.law]
    exact hq g _ hx
  apply ((Submodule.orderIsoMapComap w.e).isCompl_iff).mpr
  · rw [show Submodule.orderIsoMapComap w.e (Q.comap w.e.toLinearMap) = Q from
      (Submodule.orderIsoMapComap w.e).apply_symm_apply _]
    exact hc

end WD

end BUFM.LLC
end

end
