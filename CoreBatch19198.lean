import KDGlobalRoot
import KDFixedMass
import CoreBatch19180
import CFScalar
import CoreBatch18210
import CoreBatch19183
import IInvariant
import CoreBatch10687
import CoreBatch19191
import CoreBatch16158
import CoreBatch19176
import CoreBatch19153


-- KDTower
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
structure Tower (π : GK K →* G) (r : G →* E) (V : FieldView K F)
    (ρ : E ≃* (F ≃ₐ[K] F)) : Prop where
  onto : Function.Surjective (r.comp π)
  over : V.emb.range = r.ker.comap π
  above : ∀ g x, V.subfield (ρ (r (π g)) x) = actOn g (V.subfield x)

lemma tower (q : Restricted S π) (hc : IsLocallyConstant r) (hr : Function.Surjective r) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
      (_ : IsGalois K F) (V : FieldView K F) (ρ : E ≃* (F ≃ₐ[K] F)), Tower π r V ρ := by
  let m := r.comp π
  have h : IsLocallyConstant m := hc.comp_continuous q.quotient.continuous
  have hs : Function.Surjective m := hr.comp q.quotient.surjective
  let L := Complete.extension m
  obtain ⟨fin,gal⟩ := Complete.properties m h
  haveI := NumberField.of_module_finite K L
  obtain ⟨s,hs'⟩ := Complete.restriction m h hs
  refine ⟨L,inferInstance,inferInstance,inferInstance,gal,subview L,s,hs,
    (subview_range L).trans (Complete.extension_eq m h),?_⟩
  intro g x
  rw [subview_eq,subview_eq]
  exact hs' g x

def shifted (V : FieldView K F) : GK K →* RingAut (AlgebraicClosure F) where
  toFun g := (V.e.symm.trans ((actOn g).trans V.e)).toRingEquiv
  map_one' := RingEquiv.ext fun x => V.e.apply_symm_apply x
  map_mul' g h := RingEquiv.ext fun x => by
    change V.e (actOn g (actOn h (V.e.symm x))) =
      V.e (actOn g (V.e.symm (V.e (actOn h (V.e.symm x)))))
    rw [AlgEquiv.symm_apply_apply]

lemma shifted_eq (V : FieldView K F) (g : GK K) (a : AlgebraicClosure K) :
    shifted V g (V.e a) = V.e (actOn g a) := by
  change V.e (actOn g (V.e.symm (V.e a))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma shifted_emb (V : FieldView K F) (g : GK F) (a : AlgebraicClosure F) :
    shifted V (V.emb g) a = actOn g a := by
  obtain ⟨x,rfl⟩ := V.e.surjective a
  rw [shifted_eq,V.compat]

lemma Tower.on_base (t : Tower π r V ρ) (g : GK K) (x : F) :
    shifted V g (algebraMap F (AlgebraicClosure F) x) =
      algebraMap F (AlgebraicClosure F) (ρ (r (π g)) x) := by
  rw [← V.over,shifted_eq,← t.above,V.over]
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDTowerRoot
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
def root_shift (V : FieldView K F) (p : ℕ) [Fact p.Prime] :
    Action (GK K) (Mu F p 1) := subAct (A:=Dvr.unitAction (shifted V))
      (fun g x hx => show p^1 • Dvr.unitAction (shifted V) g x = 0 by
        rw [← map_nsmul,show p^1 • x = 0 from hx,map_zero])

def back (V : FieldView K F) (z : Mu F p 1) : Mu K p 1 :=
  let i := (Units.map V.e.symm.toRingEquiv.toMonoidHom).toAdditive
  ⟨i z.val,show p^1 • i z.val = 0 by
    rw [← map_nsmul,show p^1 • z.val = 0 from z.prop,map_zero]⟩

lemma root_shift_eq (V : FieldView K F) (g : GK K) (z : Mu F p 1) :
    valSc (root_shift V p g z).val = shifted V g (valSc z.val) := rfl

def Rooted (π : GK K →* G) (r : G →* E) (V : FieldView K F) (W : Action E (Mu F p 1)) :=
  ∀ g z, valSc (W (r (π g)) z).val = shifted V g (valSc z.val)

include t in
lemma Tower.rooted (A : Action E (Mu K p 1)) (h : Compatible π (A.comp r)) :
    ∃ W : Action E (Mu F p 1), Rooted π r V W := by
  have hf : Factors (r.comp π) (root_shift V p) := by
    intro g hg
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    apply sc_injective
    rw [root_shift_eq]
    have he : Sc K g (back V z).val = (back V z).val := by
      rw [← h g,MonoidHom.comp_apply,show r (π g) = 1 from hg,map_one];rfl
    exact (congrArg (V.e ∘ valSc) he).trans (V.e.apply_symm_apply (valSc z.val))
  obtain ⟨W,hW⟩ := hf.model t.onto
  exact ⟨W,fun g z => congrArg (fun f : Action (GK K) (Mu F p 1) => valSc (f g z).val) hW⟩

lemma res_one (W : Action E M) : Tunnel.res r (W.comp r) = 1 := by
  apply MonoidHom.ext
  intro x
  change W (r x.val) = 1
  rw [show r x.val = 1 from x.prop,map_one]

lemma Tower.compatible (e : Rooted π r V W) :
    Compatible (on_group t.over) (Tunnel.res r (W.comp r)) := by
  intro g z
  apply sc_injective
  exact (e (V.emb g) z).trans (shifted_emb V g _)
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDTowerPull
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
lemma Tower.normal (t : Tower π r V ρ) (g : GK K) (k : GK F) :
    g⁻¹ * V.emb k * g ∈ V.emb.range := by
  have hv : r (π (V.emb k)) = 1 := t.over.le ⟨k,rfl⟩
  rw [t.over]
  change r (π (g⁻¹ * V.emb k * g)) = 1
  simp only [map_mul,map_inv,hv,mul_one,inv_mul_cancel]

def Tower.change (t : Tower π r V ρ) (g : GK K) : GK F →* GK F :=
  MonoidHom.mk' (fun k => (t.normal g k).choose) (by
    intro x y
    apply V.injective
    rw [map_mul,(t.normal g (x*y)).choose_spec,(t.normal g x).choose_spec,
      (t.normal g y).choose_spec,map_mul]
    group)

lemma Tower.emb_change (t : Tower π r V ρ) (g : GK K) (k : GK F) :
    V.emb (t.change g k) = g⁻¹ * V.emb k * g := (t.normal g k).choose_spec

lemma Tower.compare (t : Tower π r V ρ) (g : GK K) (k : GK F) (a : AlgebraicClosure F) :
    shifted V g (actOn (t.change g k) a) = actOn k (shifted V g a) := by
  rw [← shifted_emb V (t.change g k),← shifted_emb V k]
  change (shifted V g * shifted V (V.emb (t.change g k))) a = (shifted V (V.emb k) * shifted V g) a
  rw [← map_mul,← map_mul,t.emb_change,← mul_assoc,mul_inv_cancel_left]

lemma Tower.pull (t : Tower π r V ρ) (g : GK K) (k : GK F) :
    on_group t.over (t.change g k) = Tunnel.pull r (π g) (on_group t.over k) := by
  apply Subtype.ext
  change π (V.emb (t.change g k)) = (π g)⁻¹ * π (V.emb k) * π g
  rw [t.emb_change,map_mul,map_mul,map_inv]

lemma Tower.change_preserves (t : Tower π r V ρ) (g : GK K) (i k : GK F)
    (h : on_group t.over i = on_group t.over k) :
    on_group t.over (t.change g i) = on_group t.over (t.change g k) := by
  rw [t.pull,t.pull,h]
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDTowerOrbit
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
def Tower.orbit (t : Tower π r V ρ) (e : Rooted π r V W) (u : Cohomology r W) :
    OrbitData (on_group t.over) (Dvr.fieldAut ρ) (Tunnel.res r (W.comp r)) := by
  let a (g : E) := (t.onto g).choose
  have b (g : E) : r (π (a g)) = g := (t.onto g).choose_spec
  refine ⟨W,u.first,u.second,fun g => shifted V (a g),fun g => t.change (a g),?_,
    fun g => t.compare (a g),fun g => t.change_preserves (a g),?_,?_,?_⟩
  · intro g x
    rw [t.on_base,b];rfl
  · intro g z
    exact (congrArg (fun k => valSc (W k z).val) (b g).symm).trans (e (a g) z)
  · intro g z
    refine ⟨Tunnel.rollOne r (W.comp r) (π (a g)) z,?_,fun k => ?_⟩
    · have he : u.first g = Tunnel.oneAct r (W.comp r) (π (a g)) :=
        (congrArg u.first (b g).symm).trans (DFunLike.congr_fun u.left _)
      rw [he,Tunnel.one_apply]
    rw [t.pull]
    exact e (a g) _
  intro g z
  refine ⟨Tunnel.rollTwo r (W.comp r) (π (a g)) z,?_,fun i k => ?_⟩
  · have he : u.second g = Tunnel.twoAct r (W.comp r) (π (a g)) :=
      (congrArg u.second (b g).symm).trans (DFunLike.congr_fun u.right _)
    rw [he,Tunnel.two_apply]
  rw [t.pull,t.pull]
  exact e (a g) _

include t in
lemma Tower.tame [Finite E] [Finite M]
    (q : Restricted S π) (hp : ContainsP S p) (hs : S.Finite) (d : FiniteReciprocity.{u})
    (hc : IsLocallyConstant r) (hr : Function.Surjective r)
    (hm : p.Coprime (Nat.card E)) (e : Rooted π r V W) (A : Action E M)
    (hk : Killed p M) [Finite (Mu F p 1)] :
    letI := Archimedean.arch (Dvr.fieldAut ρ)
    letI := siteAction (Dvr.fieldAut ρ) p
    Bounded (A.comp r) ∧ ratio (A.comp r) =
      (charge hm A W).norm (Orbit.plain E (RealSites F p)) /
      (charge hm A W).norm (Orbit.plain E (InfinitePlace F)) := by
  haveI : Finite (upper F S) := (above_finite hs).to_subtype
  let u := cohomology hr W
  obtain ⟨b,hv⟩ := OrbitData.mass (on_restricted q t.over) (above_p hp)
    (t.compatible e) (t.orbit e u) (upper_stable S ρ) d (charge hm A W) (res_one W)
  obtain ⟨f,j⟩ := rate hm hr hc hk (mu_card F p) u b A
  exact ⟨f,j.trans hv⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDArchOrbit
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
open Fibres NumberField.InfinitePlace
open scoped NumberField
def project (V : FieldView K F) (x : topPlaces K) : InfinitePlace F :=
  contract ((across V).symm x)

lemma project_apply (V : FieldView K F) (x : topPlaces K) (a : F) :
    project V x a = x (V.subfield a) := by
  change x (V.e.symm (algebraMap F _ a)) = _
  rw [← V.over,AlgEquiv.symm_apply_apply]

lemma project_onto (V : FieldView K F) : Function.Surjective (project V) := by
  intro y
  obtain ⟨R⟩ := System.choose F
  refine ⟨across V (R.apex y),?_⟩
  rw [project,Equiv.symm_apply_apply,R.apex_over]

include t in
lemma Tower.moves (g : GK K) (x : topPlaces K) :
    letI := Archimedean.arch (Dvr.fieldAut ρ)
    project V (g • x) = r (π g) • project V x := by
  letI := Archimedean.arch (Dvr.fieldAut ρ)
  apply DFunLike.ext
  intro a
  rw [project_apply]
  change x (actOn g⁻¹ (V.subfield a)) = project V x (ρ (r (π g))⁻¹ a)
  rw [project_apply,← map_inv,← map_inv,t.above]

include t in
lemma Tower.fibres (x y : topPlaces K) (h : project V x = project V y) :
    ∃ g : GK K, r (π g) = 1 ∧ g • x = y := by
  obtain ⟨g,hg⟩ := conjugate _ _ h
  refine ⟨V.emb g,t.over.le ⟨g,rfl⟩,?_⟩
  have e := congrArg (across V) hg
  rw [across_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e
  exact e

include t in
lemma Tower.arch_count [Finite M] (A : Action E M) (R : System K) :
    letI := Archimedean.arch (Dvr.fieldAut ρ)
    Nat.card (sectionSet (InfinitePlace F) A) =
      ∏ v : InfinitePlace K, Nat.card (Mirror.stable A (r (π (R.t v)))) := by
  letI := Archimedean.arch (Dvr.fieldAut ρ)
  rw [← Fibres.pulled (r.comp π) t.onto (project V) (project_onto V) t.moves t.fibres A,
    R.frame.count]
  rfl
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDRealOrbit
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
open Fibres NumberField.InfinitePlace
open scoped NumberField
lemma no_complex [Finite E] (hm : p.Coprime (Nat.card E)) (hp : p = 2)
    {g : E} (hg : g*g = 1) : g = 1 := by
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (show g^p = 1 by rw [hp,pow_two,hg]))
    (orderOf_dvd_natCard g)
  rw [hm.gcd_eq_one] at h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h)

def contractReal (K : Type u) [Field K] [Algebra K F] (x : RealSites F p) :
    RealSites K p := ⟨x.val.comp (algebraMap K F),x.prop⟩

lemma contractReal_move (ρ : E ≃* (F ≃ₐ[K] F)) (g : E) (x : RealSites F p) :
    letI := siteAction (Dvr.fieldAut ρ) p
    contractReal K (g • x) = contractReal K x :=
  Subtype.ext (RingHom.ext fun a => congrArg x.val ((ρ g⁻¹).commutes a))

lemma real_free (ρ : E ≃* (F ≃ₐ[K] F)) (g : E) (x : RealSites F p) :
    letI := siteAction (Dvr.fieldAut ρ) p
    g • x = x ↔ g = 1 := by
  letI := siteAction (Dvr.fieldAut ρ) p
  refine ⟨fun h => inv_eq_one.mp (ρ.injective ?_),fun h => by rw [h,one_smul]⟩
  rw [map_one]
  exact AlgEquiv.ext fun y => x.val.injective (RingHom.congr_fun (congrArg Subtype.val h) y)

lemma real_transitive [IsGalois K F] (ρ : E ≃* (F ≃ₐ[K] F)) (x y : RealSites F p)
    (h : contractReal K x = contractReal K y) :
    letI := siteAction (Dvr.fieldAut ρ) p
    ∃ g : E, g • x = y := by
  letI := siteAction (Dvr.fieldAut ρ) p
  have h' : (realEmb x.val).comp (algebraMap K F) = (realEmb y.val).comp (algebraMap K F) :=
    RingHom.ext fun z => congrArg Complex.ofReal (RingHom.congr_fun (congrArg Subtype.val h) z)
  obtain ⟨g,hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq _ _ h'
  obtain ⟨a,rfl⟩ := ρ.surjective g
  refine ⟨a,Subtype.ext (RingHom.ext fun z => Complex.ofReal_injective ?_)⟩
  change ((x.val (ρ a⁻¹ z) : ℝ) : ℂ) = _
  rw [map_inv]
  exact RingHom.congr_fun hg z

include t in
lemma Tower.extend_real [Finite E] (hm : p.Coprime (Nat.card E)) :
    Function.Surjective (contractReal (F:=F) (p:=p) K) := by
  intro χ
  obtain ⟨c,hc⟩ := lift_exists χ.val
  obtain ⟨i,hi,h⟩ := hc.lift
  have he : r (π c) = 1 := no_complex hm χ.property (by
    rw [← map_mul,← map_mul,hc.square,map_one,map_one])
  let j := i.comp V.subfield.toRingHom
  have hj : ComplexEmbedding.IsReal j := by
    apply ComplexEmbedding.isReal_iff.mpr
    refine RingHom.ext fun x => ?_
    change star (i (V.subfield x)) = i (V.subfield x)
    have hf := t.above c x
    rw [he,map_one] at hf
    exact (h (V.subfield x)).symm.trans (congrArg i hf.symm)
  obtain ⟨ψ,hψ⟩ := real_given hj
  refine ⟨⟨ψ,χ.property⟩,Subtype.ext (RingHom.ext fun x => Complex.ofReal_injective ?_)⟩
  change realEmb ψ (algebraMap K F x) = realEmb χ.val x
  rw [hψ]
  exact (congrArg i (V.subfield.commutes x)).trans (hi x)
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDRealCount
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {r : G →* E} {ρ : E ≃* (F ≃ₐ[K] F)}
variable (t : Tower π r V ρ) {W : Action E (Mu F p 1)}
open Fibres NumberField.InfinitePlace
open scoped NumberField
include t in
lemma Tower.real_count [IsGalois K F] [Finite E] [Finite M]
    (hm : p.Coprime (Nat.card E)) (A : Action E M) :
    letI := siteAction (Dvr.fieldAut ρ) p
    Nat.card (sectionSet (RealSites F p) A) = Nat.card M ^ Nat.card (RealSites K p) := by
  letI := siteAction (Dvr.fieldAut ρ) p
  letI := Fintype.ofFinite (RealSites K p)
  have hu := t.extend_real hm
  choose x hx using hu
  let Y : Frame E (RealSites F p) (RealSites K p) := {
    atX := x
    t := fun _ => 1
    stab := fun χ g => (real_free ρ g (x χ)).trans (by simp)
    separate := fun y z g h => by
      have he := congrArg (contractReal K) h
      rwa [contractReal_move,hx,hx] at he
    cover := fun χ => ⟨contractReal K χ,real_transitive ρ _ _ (hx _)⟩ }
  rw [Y.count,Nat.card_eq_fintype_card (α:=RealSites K p),← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_congr rfl (fun _ _ => Mirror.identity A)

lemma real_card (K : Type u) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) = nrRealPlaces K := by
  have h : Function.Bijective (fun σ : K →+* ℝ =>
      (⟨realEmb σ,emb_real σ⟩ : {φ : K →+* ℂ // ComplexEmbedding.IsReal φ})) := by
    refine ⟨fun a b e => real_unique.mp (congrArg InfinitePlace.mk (congrArg Subtype.val e)),?_⟩
    intro φ
    obtain ⟨σ,he⟩ := real_given φ.property
    exact ⟨σ,Subtype.ext he⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h),Nat.card_eq_fintype_card,card_real_embeddings]

lemma real_sites_card (K : Type u) [Field K] [NumberField K] (p : ℕ) :
    Nat.card (RealSites K p) = if p = 2 then nrRealPlaces K else 0 := by
  split
  · rename_i hp
    let e : RealSites K p ≃ (K →+* ℝ) := ⟨Subtype.val,fun χ => ⟨χ,hp⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e,real_card]
  rename_i hp
  haveI : IsEmpty (RealSites K p) := ⟨fun χ => hp χ.property⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
end Earth
end BUFM.PositiveBG.Signed
end

end


-- TSharp
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
open BUFM.Periods.DivisionTower
variable {k : Type v} {K D : Type u} {R : Type w} [Field k] [Field K] [CommRing R] [IsDomain R]
    [Field D] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {j : K →ₐ[k] R} {r : R →+* D} {H : Subring D}
    {t : D} {a : K} {x : R} {m n : ℕ} {v : K → ℚ}

theorem ScalarData.sharpLines [FiniteDimensional k K]
    {S : Type u} [CommRing S] [Algebra K S] [Algebra k S] [Algebra K D]
    (A : ScalarData σ φ j r H t v) (δ : S →ₗ[k] S) (Φ : S →ₐ[k] S)
    (i : S →ₐ[K] D) (e : R →ₐ[k] S) (he : Function.Injective e)
    (hmon : ∀ x, δ x = 0 → ∃ y, x = e y) (hφ : ∀ y, Φ (e y) = e (φ y))
    (hi : ∀ y, i (e y) = r y) (hj : ∀ a, e (j a) = algebraMap K S a) :
    SharpLines δ Φ i t H v := by
  intro a m x hx h₀ h₁ hm ht
  have lift (b : R) (h : Φ (e b) * algebraMap K S a = e b) :
      φ b * j a = b := by
    apply he
    rw [map_mul,hj,←hφ,h]
  obtain ⟨b,rfl⟩ := hmon x h₀
  rw [hi] at ht
  have hb := lift b h₁
  rw [hi]
  exact (A.sharp ((map_ne_zero_iff _ he).mp hx) hb hm ht).2.2


end BUFM.Periods.FilteredDescent
end

end


-- ISimpleCover
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {c : K}

def SimpleCover (h : Compatible δ φ σ) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D)
    (H : Subring D) (v : K → ℚ) : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {f : ℤ → Submodule L (L ⊗[K] V)},
      Good f → Balanced v ψ (0 : V →ₗ[K] V) f ⊤ →
      IrreducibleObject ψ 0 → ∀ x : R ⊗[K] V, x ≠ 0 → x ∈ space h ψ 0 i l (steps t H) f →
        Cover h ψ 0 i l t H f ⊤

theorem Stage.from_nonzero (s : Stage h i l t H v c) (tr : Transfer h i l t H v c)
    (ih : Smaller h i l t H v c (finrank K V)) (sc : SimpleCover h i l t H v)
    (hψ : Function.Bijective ψ) (hf : Good f) (hb : Balanced v ψ (0 : V →ₗ[K] V) f ⊤)
    (hg : Good g) (he : hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V))
    (hx : ∃ x : R ⊗[K] V, x ≠ 0 ∧ x ∈ space h ψ 0 i l (steps t H) g) :
    Cover h ψ 0 i l t H f ⊤ := by
  have ho : Object ψ 0 c :=
    ⟨hψ,fun _ ↦ by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,smul_zero],
      ⟨1,pow_one _⟩⟩
  obtain ⟨x,hx,hx'⟩ := hx
  apply s.inductive_step tr ih ho hf hb
  intro _ hs
  exact ⟨g,hg,he,sc hg (balanced_other s.zero hs hb hg he) hs x hx hx'⟩

theorem Stage.from_smaller (s : Stage h i l t H v c)
    (ih : ∀ n, Smaller h i l t H v c n) (o : Object ψ A c) :
    Covers h ψ A i l t H v := by
  intro U g hg hu
  obtain ⟨ha,hp,_⟩ := id hu
  apply Cover.inclusion hp ha
  refine ih _ (o.sub hp ha) (hg.pull (tensor_inj L U.subtype_injective)) ?_ (Nat.lt_succ_self _)
  exact balanced_pull (f:=U.subtype) s.order U.subtype_injective o.bij.1
    (fun _ ↦ rfl) (fun _ ↦ rfl) hg (by rw [Submodule.range_subtype];exact hu)

theorem Stage.reduce (s : Stage h i l t H v c) (tr : Transfer h i l t H v c)
    {n : ℕ} (ih : Smaller h i l t H v c n)
    (simple : ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
        {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {f : ℤ → Submodule L (L ⊗[K] V)},
        finrank K V ≤ n → Function.Bijective ψ → SemiLinear.Simple ψ →
        Good f → Balanced v ψ (0 : V →ₗ[K] V) f ⊤ → Cover h ψ 0 i l t H f ⊤) :
    Smaller h i l t H v c (n+1) := by
  intro V _ _ _ ψ A f o hf hb hr
  have hle := Nat.le_of_lt_succ hr
  have ih' : Smaller h i l t H v c (finrank K V) := by
    intro W _ _ _ η B g o' hg hb' hr'
    exact ih o' hg hb' (hr'.trans_le hle)
  apply s.inductive_step tr ih' o hf hb
  intro hz hs
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hz
  have ha := nil_of_simple o hs
  subst A
  have hs' : SemiLinear.Simple ψ :=
    fun U hu ↦ hs U hu (fun _ _ ↦ U.zero_mem)
  exact ⟨f,hf,rfl,simple hle o.bij hs' hf hb⟩





end BUFM.Periods.FilteredDescent
end

end


-- IBalanced
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B L C V : Type u} [Field K] [Field B] [Field L] [Field C] [Algebra K B]
    [Algebra K L] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra L C] [IsScalarTower K L C] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : ℤ → Submodule L (L ⊗[K] V)}
    {U : Submodule B (B ⊗[K] V)}

open BUFM.Periods.Weil.RationalDescent.Trivialization BUFM.Periods.Weil.RationalDescent
variable {σ : K ≃+* K} {τ : B ≃+* B} {ψ : V →ₛₗ[σ.toRingHom] V}
    {e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a)} {w : B → ℚ} {v : K → ℚ}
    {G : Type w} [Group G] [Fintype G] [CharZero B] {ρ : G →* (B ≃ₐ[K] B)}

theorem positive_conjugate (hw : InvariantOrder w τ) (hψ : Function.Bijective ψ)
    {γ : B ≃ₐ[K] B} {ξ : C ≃ₐ[K] C}
    (hc : ∀ a, γ (τ a)=τ (γ a)) (hi : ∀ a, w (γ a)=w a)
    (he : ∀ a, ξ (algebraMap B C a) = algebraMap B C (γ a))
    (hl : ∀ a, ξ (algebraMap L C a) = algebraMap L C a)
    (hf : Good f) (hp : positive w (extend e ψ) (ascend B C f) U) :
    positive w (extend e ψ) (ascend B C f) (conjugate γ U) := by
  obtain ⟨hp,hp'⟩ := hp
  refine ⟨conjugate_stable hc hp,?_⟩
  rw [conjugate_newton hw hψ hc hi hp,hodge_degree (ascend_good hf).decreasing,
    ascend_conjugate he hl,←hodge_degree (ascend_good hf).decreasing]
  exact hp'

theorem ascend_hodge (hf : Good f) :
    hodge (ascend B C f) (⊤ : Submodule B (B ⊗[K] V)) = hodge f (⊤ : Submodule K V) := by
  rw [hodge_degree (ascend_good hf).decreasing,hodge_degree hf.decreasing,
    Submodule.baseChange_top,Submodule.baseChange_top,ascend_degree]

theorem ascend_balanced (hw : InvariantOrder w τ) (hw₀ : w 1=0) (hψ : Function.Bijective ψ)
    (hw' : ∀ a, w (algebraMap K B a)=v a)
    (hρ : ∀ x : B, (∀ γ, ρ γ x=x) → ∃ c : K, x=algebraMap K B c)
    (hc : ∀ γ a, ρ γ (τ a)=τ (ρ γ a)) (hi : ∀ γ a, w (ρ γ a)=w a)
    (hh : ∀ γ, ∃ ξ : C ≃ₐ[K] C, (∀ a, ξ (algebraMap B C a) = algebraMap B C (ρ γ a)) ∧
      (∀ a, ξ (algebraMap L C a) = algebraMap L C a))
    (hs : ∀ U : Submodule K V, (∀ x∈U, ψ x∈U) → U=⊥ ∨ U=⊤)
    (hf : Good f) (hb : Balanced v ψ (0 : V →ₗ[K] V) f ⊤) :
    Balanced w (extend e ψ) (0 : B ⊗[K] V →ₗ[B] B ⊗[K] V) (ascend B C f) ⊤ := by
  obtain ⟨_,ht,ht',_⟩ := hb
  let η := extend e ψ
  let F := ascend B C f
  have hF : Good (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) F := ascend_good hf
  have hp : preserved η (⊤ : Submodule B (B ⊗[K] V)) := fun _ _ ↦ trivial
  have ht'' : hodge F (⊤ : Submodule B (B ⊗[K] V)) = Trivialization.newton w η ⊤ hp :=
    (ascend_hodge (B:=B) (C:=C) hf).trans (ht'.trans (extend_newton hw hψ hw' hp ht).symm)
  refine descend_positive hw hw₀ (extend_bijective e hψ).1 hF hp ht''
    (fun W γ ↦ conjugate (ρ γ) W) ?_ (fun W γ ↦ conjugate_rank (ρ γ) W) ?_
  · intro W hW γ
    obtain ⟨ξ,he,hl⟩ := hh γ
    exact positive_conjugate (e:=e) hw hψ (hc γ) (hi γ) he hl hf hW
  intro W ha ha'
  exact invariant_top (e:=e) (ψ:=ψ) hρ (conjugate_invariant ρ W) ha hs ha'


end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IStep
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B L C V : Type u} [Field K] [Field B] [Field L] [Field C] [Algebra K B]
    [Algebra K L] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra L C] [IsScalarTower K L C] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : ℤ → Submodule L (L ⊗[K] V)}
    {U : Submodule B (B ⊗[K] V)}

variable {D : Type u} [Field D] [Algebra K D] [Algebra B D] [IsScalarTower K B D]
    {l : L →ₐ[K] D} {t : D} {H : Subring D}
    {m : C →ₐ[K] D} {m' : C →ₐ[B] D}
    {g : ℤ → Submodule C (C ⊗[K] V)}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
variable {k : Type v} [Field k] {R : Type u} [CommRing R] [Algebra K R] [Algebra B R]
    [IsScalarTower K B R] [Algebra k R] [Algebra k K] [Algebra k B]
    {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {τ : B ≃ₐ[k] B} {h : Compatible δ φ σ} {h' : Compatible δ φ τ}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {e : ∀ a, τ.toRingEquiv (algebraMap K B a) = algebraMap K B (σ.toRingEquiv a)}
    {i : R →ₐ[K] D} {i' : R →ₐ[B] D}

variable [IsDomain R] {w : B → ℚ} {v : K → ℚ} {c : B}
    {G : Type w} [Group G] [Fintype G] [CharZero B] {ρ : G →* (B ≃ₐ[K] B)}

theorem enlarge_hodge (hg : Good g) :
    hodge (fun n ↦ expand B (g n)) (⊤ : Submodule B (B ⊗[K] V)) =
      hodge g (⊤ : Submodule K V) := by
  rw [hodge_degree (expand_good (B:=B) hg).decreasing,hodge_degree hg.decreasing,
    Submodule.baseChange_top,Submodule.baseChange_top,expand_degree]

theorem sufficient (s : Stage h' i' m' t H w c) (tr : Transfer h' i' m' t H w c)
    (sc : SimpleCover h' i' m' t H w) {n : ℕ} (ih : Smaller h' i' m' t H w c n)
    (hi : ∀ r, i' r=i r) (hm : ∀ a, m' a=m a)
    (hl : ∀ a, m (algebraMap L C a)=l a) (hc : ∀ a, m a ∈ H)
    (hb : ∀ a, algebraMap B D a ∈ H)
    (he : ∀ a, τ.toRingEquiv (algebraMap K B a) = algebraMap K B (σ.toRingEquiv a))
    (hw' : ∀ a, w (algebraMap K B a)=v a)
    (hρ : ∀ x : B, (∀ γ, ρ γ x=x) → ∃ a : K, x=algebraMap K B a)
    (hcomm : ∀ γ a, ρ γ (τ a)=τ (ρ γ a)) (hi' : ∀ γ a, w (ρ γ a)=w a)
    (hh : ∀ γ, ∃ ξ : C ≃ₐ[K] C, (∀ a, ξ (algebraMap B C a) = algebraMap B C (ρ γ a)) ∧
      (∀ a, ξ (algebraMap L C a) = algebraMap L C a))
    (hr : finrank K V ≤ n) (hψ : Function.Bijective ψ) (hs : SemiLinear.Simple ψ)
    (hf : Good f) (hbal : Balanced v ψ (0 : V →ₗ[K] V) f ⊤)
    (hg : Good g) (hd : hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V))
    (hx : ∃ x : R ⊗[K] V, x ≠ 0 ∧ frob h ψ x=x ∧ mono h (0 : V →ₗ[K] V) x=0 ∧
      Filtered m t H g (FilteredDescent.push i x)) : Cover h ψ 0 i l t H f ⊤ := by
  have hb' := ascend_balanced (e:=he) s.order s.zero hψ hw' hρ hcomm hi' hh hs hf hbal
  have ih' : Smaller h' i' m' t H w c (finrank B (B ⊗[K] V)) := by
    rw [enlarge_rank]
    intro Y _ _ _ η A F o hF hbF hr'
    exact ih o hF hbF (hr'.trans_le hr)
  obtain ⟨x,hx,hx',hx'',hy⟩ := hx
  have hX := across_solution (e:=he) (h':=h') hi hm hx hx' hx'' hy
  have hdeg := ((enlarge_hodge (B:=B) hg).trans hd).trans
    (ascend_hodge (B:=B) (C:=C) hf).symm
  have hq := s.from_nonzero tr ih' sc (extend_bijective he hψ)
    (ascend_good (B:=B) (C:=C) hf) hb' (expand_good (B:=B) hg) hdeg hX
  exact across_cover (e:=he) hi hm hl hc hb hq


end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IFramed
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.DivisionTower
attribute [local instance] Canonical.restricted Canonical.tower

theorem IrreducibleObject.frame {G : Set (D →+* D)}
    (hobj : IrreducibleObject ψ A)
    (x : R ⊗[K] V) (hne : x ≠ 0) (hx : x ∈ space h ψ A i l (steps t H) f)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f) 
    (hs : Lines δ φ i t H v) (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hn : IsNilpotent (A : Module.End K V))
    (hb : Balanced v ψ A f ⊤) : Framed h ψ A i l t H f := by
  let S := space h ψ A i l (steps t H) f
  have hy := stable_rows h ψ A f (G:=G) (i:=i) (l:=l) (t:=t) (H:=H)
    (fun g hg' ↦ ⟨(hg g hg').choose⟩)
  obtain ⟨U,⟨Y⟩⟩ := chart_exists (z:=fun s : S ↦ s.val) (Module.finBasis K V) hi hrat hy
  obtain ⟨_,_,_,hm⟩ := hb
  obtain ⟨hU,m,hA,hval,hδ,hφ,htm⟩ := Y.laws hd hl hf.decreasing ht hp hf.first hf.last hn
  obtain ⟨u,_,_⟩ := hs _ _ _ Y.mat_nz hδ hφ (hval.trans_le (hm U le_top hU hA)) htm
  have htop : U = ⊤ := by
    refine (hobj U hU hA).resolve_left ?_
    intro e
    apply hne
    have hmem : x ∈ U.baseChange R := by
      rw [←Y.span u]
      exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    rw [e,Submodule.baseChange_bot] at hmem
    exact hmem
  subst U
  have hspan := Y.picked.span u
  rw [Submodule.baseChange_top] at hspan
  have hind := Fintype.linearIndependent_iff.mpr (Y.independent u)
  refine ⟨Basis.mk hind hspan.ge,?_⟩
  intro j
  rw [Basis.mk_apply]
  exact (Y.a j).property


end BUFM.Periods.FilteredDescent
end

end


-- SpAlgebraicTensor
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

namespace Spectrum

namespace TensorCopy
open BUFM.Jacquet.Whittaker.AtInfinity
open scoped TensorProduct
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {A : Subalgebra F (Module.End F V)} {M : Submodule F V}
abbrev HomSlot (A : Subalgebra F (Module.End F V)) := {T : Module.End F V // Commutes A T}

def hull (M : Submodule F V) (S : Set (HomSlot A)) : Submodule F V :=
  Submodule.span F {z | ∃ t ∈ S, ∃ y ∈ M, t.val y = z}
variable {S U : Set (HomSlot A)} {t : HomSlot A}

theorem in_hull (ht : t ∈ S) (y : V) (hy : y ∈ M) : t.val y ∈ hull M S :=
  Submodule.subset_span ⟨t,ht,y,hy,rfl⟩

theorem hull_mono (M : Submodule F V) (h : S ⊆ U) : hull M S ≤ hull M U := by
  apply Submodule.span_le.mpr
  rintro z ⟨t,ht,y,hy,rfl⟩
  exact in_hull (h ht) y hy

theorem hull_keeps (h : Keeps A M) (S : Set (HomSlot A)) : Keeps A (hull M S) := by
  intro g hg
  suffices hull M S ≤ (hull M S).comap g from fun _ hv ↦ this hv
  apply Submodule.span_le.mpr
  rintro z ⟨t,ht,y,hy,rfl⟩
  change g (t.val y) ∈ hull M S
  rw [← t.property _ hg]
  exact in_hull ht _ (h g hg y hy)

def freeSlots (M : Submodule F V) (S : Set (HomSlot A)) : Prop :=
  ∀ t ∈ S, ∀ x ∈ M, t.val x ∈ hull M (S \ {t}) → x = 0

theorem maximal_free (A : Subalgebra F (Module.End F V)) (M : Submodule F V) :
    ∃ S : Set (HomSlot A), Maximal (freeSlots M) S := by
  apply zorn_subset {S | freeSlots M S}
  intro c hc hd
  refine ⟨⋃₀ c, ?_,fun _ h ↦ Set.subset_sUnion_of_mem h⟩
  intro t ht x hx he
  obtain ⟨s,hs,hts⟩ := Set.mem_sUnion.mp ht
  haveI : Nonempty c := ⟨⟨s,hs⟩⟩
  let B (q : c) := hull M (q.val \ {t})
  have hdir : Directed (· ≤ ·) B := by
    intro a b
    obtain ⟨q,hq,ha,hb⟩ := hd.directedOn _ a.property _ b.property
    exact ⟨⟨q,hq⟩,hull_mono _ (Set.diff_subset_diff_left ha),hull_mono _ (Set.diff_subset_diff_left hb)⟩
  have hle : hull M (⋃₀ c \ {t}) ≤ ⨆ q, B q := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,⟨hi,hne⟩,y,hy,rfl⟩
    obtain ⟨q,hq,hiq⟩ := Set.mem_sUnion.mp hi
    exact Submodule.mem_iSup_of_mem (p:=B) ⟨q,hq⟩ (in_hull (S:=q \ {t}) (t:=i) ⟨hiq,hne⟩ y hy)
  obtain ⟨q,hq⟩ := (Submodule.mem_iSup_of_directed B hdir).mp (hle he)
  obtain ⟨w,hw,hsw,hqw⟩ := hd.directedOn _ hs _ q.property
  exact hc hw t (hsw hts) x hx (hull_mono M (Set.diff_subset_diff_left hqw) hq)
end TensorCopy

end Spectrum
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

namespace Spectrum

namespace TensorCopy
open BUFM.Jacquet.Whittaker.AtInfinity
open scoped TensorProduct
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {A : Subalgebra F (Module.End F V)} {M : Submodule F V}
variable {S U : Set (HomSlot A)} {t : HomSlot A}

theorem hull_except (M : Submodule F V) (S : Set (HomSlot A)) (t g : HomSlot A) :
    hull M (insert t S \ {g}) ≤ M.map t.val ⊔ hull M (S \ {g}) := by
  apply Submodule.span_le.mpr
  rintro z ⟨i,⟨hi,hne⟩,y,hy,rfl⟩
  rcases hi with rfl | hi
  · exact Submodule.mem_sup_left ⟨_,hy,rfl⟩
  exact Submodule.mem_sup_right (in_hull (t:=i) (S:=S \ {g}) ⟨hi,hne⟩ y hy)

theorem free_add (hf : freeSlots M S)
    (h : ∀ x ∈ M, t.val x ∈ hull M S → x = 0) : freeSlots M (insert t S) := by
  intro g hg y hy he
  rcases hg with rfl | hg
  · exact h y hy (hull_mono _ (by
      rintro k ⟨h₁,h₂⟩
      exact (Set.mem_insert_iff.mp h₁).resolve_left h₂) he)
  obtain ⟨_,⟨x,hx,rfl⟩,c,hc,eq⟩ := Submodule.mem_sup.mp (hull_except M S t g he)
  have hx₀ : x = 0 := h x hx (by
    rw [eq_sub_of_add_eq eq]
    exact (hull M S).sub_mem (in_hull hg y hy) (hull_mono _ Set.diff_subset hc))
  rw [hx₀,map_zero,zero_add] at eq
  exact hf _ hg y hy (eq ▸ hc)

theorem complete_hull (j : Joint A) (h : Simple A M) (hS : Maximal (freeSlots M) S) :
    hull M S = ⊤ := by
  apply top_unique
  rw [← j.span h.2.1 h.1]
  apply Submodule.span_le.mpr
  rintro z ⟨T,hT,y,hy,rfl⟩
  let t : HomSlot A := ⟨T,hT⟩
  have hk := hull_keeps h.2.1 S
  have hp : Keeps A (M ⊓ (hull M S).comap T) := by
    rintro a ha x ⟨hx,hx'⟩
    refine ⟨h.2.1 _ ha _ hx,?_⟩
    change T (a x) ∈ hull M S
    rw [hT _ ha]
    exact hk _ ha _ hx'
  rcases h.2.2 _ inf_le_left hp with hb | hm
  · have hnew : freeSlots M (insert t S) := free_add hS.1 (by
      intro x hx hu
      have hx' : x ∈ M ⊓ (hull M S).comap T := ⟨hx,hu⟩
      rwa [hb,Submodule.mem_bot] at hx')
    have ht : t ∈ S := hS.2 hnew (Set.subset_insert t S) (Set.mem_insert _ _)
    exact in_hull ht _ hy
  have hv : y ∈ M ⊓ (hull M S).comap T := hm.symm ▸ hy
  exact hv.2
end TensorCopy

end Spectrum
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

namespace Spectrum

namespace TensorCopy
open BUFM.Jacquet.Whittaker.AtInfinity
open scoped TensorProduct
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {A : Subalgebra F (Module.End F V)} {M : Submodule F V}
variable {S U : Set (HomSlot A)} {t : HomSlot A}

def slots (M : Submodule F V) (S : Set (HomSlot A)) : (S →₀ M) →ₗ[F] V :=
  Finsupp.lsum F (fun i : S ↦ i.val.val.comp M.subtype)

theorem slots_inj (hf : freeSlots M S) : Function.Injective (slots M S) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro l hl
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ l.support
  · apply Subtype.ext
    apply hf i.val i.property _ (l i).property
    let f (j : S) := j.val.val (l j).val
    have e : f i + ∑ j ∈ l.support.erase i, f j = 0 := by
      rw [Finset.add_sum_erase _ _ hi]
      rw [slots,Finsupp.lsum_apply] at hl
      exact hl
    change f i ∈ _
    rw [eq_neg_of_add_eq_zero_left e]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro j hj
    have hne : j.val ≠ i.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
    exact in_hull (t:=j.val) (S:=S \ {i.val}) ⟨j.property,hne⟩ _ (l j).property
  exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)

theorem slots_surj (h : hull M S = ⊤) : Function.Surjective (slots M S) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro z ⟨t,ht,y,hy,rfl⟩
  refine ⟨Finsupp.single ⟨t,ht⟩ ⟨y,hy⟩,?_⟩
  rw [slots,Finsupp.lsum_single]
  rfl

theorem tensor_equiv (j : Joint A) (h : Simple A M) :
    ∃ (I : Type u) (e : M ⊗[F] (I →₀ F) ≃ₗ[F] V),
      ∀ (g : Module.End F V) (hg : g ∈ A) (x : M) (m : I →₀ F),
        g (e (x ⊗ₜ[F] m)) = e ((⟨g x,h.2.1 g hg x x.property⟩ : M) ⊗ₜ[F] m) := by
  obtain ⟨S,hS⟩ := maximal_free A M
  let e := LinearEquiv.ofBijective (slots M S)
    ⟨slots_inj hS.1, slots_surj (complete_hull j h hS)⟩
  refine ⟨S, (TensorProduct.finsuppScalarRight F M S).trans e, ?_⟩
  intro g hg x m
  simp only [LinearEquiv.trans_apply,TensorProduct.finsuppScalarRight_apply_tmul,
    Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change g (slots M S (Finsupp.single i (m i • x))) = slots M S (Finsupp.single i _)
  rw [slots,Finsupp.lsum_single,Finsupp.lsum_single,LinearMap.comp_apply,LinearMap.comp_apply,
    map_smul,map_smul,map_smul,map_smul,map_smul]
  exact congrArg (m i • ·) (i.val.property _ hg x.val).symm
end TensorCopy

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpMatrixSlots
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

namespace Spectrum

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

theorem admissible (h : CompactFamily.finiteAtType X.read) : Admissibility X.minimal := by
  have he := CompactFamily.simpleMultiplicity.fixed X.read
    (CompactFamily.isotypic.multiplicity X.read ((CompactFamily.finiteAtType_iff X.read).mp h))
  exact ⟨X.read.smooth,X.read.compact_finite,fun _ hv hf L ↦
    (CompactFamily.of_fixedTypes he L).finite hv hf⟩

def put (v : InfinitePlace K) (p : ComplexPair.{u} n) (h : HC.over (atReal (base v)) p) :
    Factor K n := (insertAt (base v) p (HC.asField h)).1

def takeM (s : Emb K) (x : Factor K n) : ComplexPair.{u} n := (evaluate s x,1)

theorem at_conj (x : Factor K n) (s : Emb K) :
    takeM (mate s) x = conjugation (takeM s x) := by
  apply Prod.ext
  · exact Units.ext (Matrix.ext fun i j ↦ (x.val i j).property s)
  exact (map_one _).symm

theorem take_field (v : InfinitePlace K) (x : Factor K n) :
    HC.over (atReal (base v)) (takeM (base v) x) := by
  intro h
  rw [← at_conj,of_decide_eq_true h]

theorem put_value (h : HC.over (atReal (base v)) p) (s : Emb K) :
    evaluate s (put v p h) = (Duality.extend (base v) p s).1 :=
  congrArg Prod.fst (insert_at (base v) p (HC.asField h) s)

theorem put_slot (h : HC.over (atReal (base v)) p) : On {v} (put v p h) := by
  apply LocalArch.same
  intro s
  rw [eval_slot,put_value]
  split
  · rfl
  next h =>
    have hn : s ≠ base v := by rintro rfl; exact h (site_base _)
    have hm : s ≠ mate (base v) := by
      rintro rfl
      exact h ((site_mate _).trans (site_base _))
    simp only [Duality.extend,if_neg hn,if_neg hm]
    rfl

theorem same_slot (hx : On {v} x) {y : Factor K n} (hy : On {v} y)
    (h : evaluate (base v) x = evaluate (base v) y) : x = y := by
  apply LocalArch.same
  intro s
  by_cases he : site s = v
  · rw [← he] at h
    rcases two s with hh | hh
    · rwa [hh] at h
    rw [hh] at h
    have hc : takeM (mate s) x = takeM (mate s) y := Prod.ext h rfl
    rw [at_conj,at_conj] at hc
    have := congrArg conjugation hc
    rw [bar_twice,bar_twice] at this
    exact congrArg Prod.fst this
  rw [← show LocalArch.slot {v} x = x from hx,← show LocalArch.slot {v} y = y from hy,
    eval_slot,eval_slot,if_neg (show site s ∉ ({v} : Set _) from he),if_neg (show site s ∉ ({v} : Set _) from he)]

theorem put_take (hx : On {v} x) : put v _ (take_field v x) = x := by
  apply same_slot (put_slot _) hx
  rw [put_value,Duality.extend,if_pos rfl]
  rfl

end AtOne

end Spectrum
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

namespace Spectrum

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

theorem k_criterion (x : Factor K n) :
    x ∈ Adelic.unitary K n ↔ ∀ s : Emb K,
      cartan (takeM s x) = conjugation (takeM s x) := by
  rw [unitary_iff]
  constructor
  · intro h s
    rw [← at_conj]
    apply Prod.ext
    · exact Units.ext (Matrix.ext fun i j ↦ h s i j)
    exact inv_one
  intro h s i j
  have e := h s
  rw [← at_conj] at e
  exact congrArg (fun z : ComplexPair.{u} n ↦ z.1.val i j) e

theorem put_compact (h : HC.over (atReal (base v)) p)
    (hk : cartan p = conjugation p) (hp : p.2 = 1) : put v p h ∈ Adelic.unitary K n := by
  rw [k_criterion]
  intro s
  have e : takeM s (put v p h) = Duality.extend (base v) p s := by
    refine Prod.ext (put_value h s) ?_
    simp only [takeM,Duality.extend]
    split
    · exact hp.symm
    split
    · change (1 : ℂˣ) = (Units.map (starRingEnd ℂ).toMonoidHom) p.2
      rw [hp,map_one]
    rfl
  rw [e,Duality.extend]
  split
  · exact hk
  split
  · rw [HC.cartan_bar,hk]
  rw [bar_one]
  exact Prod.ext (map_one _) inv_one

theorem put_action (h : HC.over (atReal (base v)) p) (g : Point K n) :
    g * HC.translation (base v) p (HC.asField h) = (g.1 * put v p h,g.2) :=
  Prod.ext rfl (mul_one g.2)

theorem rotate_on (k : HC.Rotation.{u} (atReal (base v)) n) (h : k.point.2 = 1) :
    ∃ T ∈ factorOps X v, ∀ z : X.V,
      HC.actsAt (base v) (.rotate k) z.val (T z).val := by
  let a : Adelic.unitary K n := ⟨_,put_compact k.field k.compact h⟩
  refine ⟨_,op_rotation (X:=X) (k:=a) (put_slot k.field),?_⟩
  intro z g
  rw [put_action k.field]
  rfl

theorem from_compact (k : Adelic.unitary K n) (hk : On {v} k.val) :
    ∃ d : HC.MatrixTest.{u} (atReal (base v)) n, ∀ z : X.V,
      HC.actsAt (base v) d.val z.val (X.minimal.rotate k z).val := by
  refine ⟨⟨.rotate ⟨_,take_field v k.val,(k_criterion k.val).mp k.property (base v)⟩,rfl⟩,?_⟩
  intro z g
  rw [put_action (take_field v k.val),put_take hk]
  rfl

end AtOne

end Spectrum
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

namespace Spectrum

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

theorem continuous_flow (r : Flow K n) : Continuous r.path := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hc : ContinuousAt (fun t ↦ r.path (t - u)) u :=
    r.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self u)
  have e : r.path = fun t ↦ r.path (t - u) * r.path u :=
    funext fun t ↦ by rw [← r.add,sub_add_cancel]
  rw [e]
  exact hc.mul continuousAt_const

theorem take_cont (s : Emb K) : Continuous (takeM (n:=n) s) := by
  apply Continuous.prodMk _ continuous_const
  have h : Continuous (evalAt s) := (continuous_apply s).comp continuous_subtype_val
  apply Units.continuous_iff.mpr
  refine ⟨Units.continuous_val.matrix_map h,?_⟩
  simp only [← map_inv]
  exact (Units.continuous_val.comp continuous_inv).matrix_map h

def to_line (v : InfinitePlace K) (r : Flow K n) : HC.Line.{u} (atReal (base v)) n where
  path t := takeM (base v) (r.path t)
  field t := take_field _ _
  cont := (take_cont _).comp (continuous_flow r)
  start := by rw [r.start,takeM,map_one];rfl
  add t u := by
    rw [r.add,takeM,map_mul]
    exact Prod.ext rfl (one_mul _).symm

theorem from_flow (r : Flow K n) (hr : r.support {v}) :
    ∃ d : HC.MatrixTest.{u} (atReal (base v)) n, ∀ z : X.V,
      HC.actsAt (base v) d.val z.val (X.minimal.direction r.toArc z).val := by
  refine ⟨⟨.derive (to_line v r),fun _ ↦ rfl⟩,?_⟩
  intro z g
  apply ((X.minimal.derive r.toArc z).choose_spec g.1 g.2).congr_of_eventuallyEq
  filter_upwards with t
  change (value z.val (g * HC.translation (base v) _ (HC.asField (take_field v (r.path t))))).down = _
  rw [put_action (take_field v _),put_take (hr t)]
  rfl

theorem action_unique {s : Emb K} {z y y' : Form K n}
    {t : HC.Test.{u} (atReal s) n} (h : HC.actsAt s t z y) (h' : HC.actsAt s t z y') :
    y = y' := by
  funext a b
  cases t with
  | rotate k => exact (h (a,b)).symm.trans (h' (a,b))
  | derive l => exact ULift.ext _ _ ((h (a,b)).unique (h' (a,b)))

end AtOne

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
