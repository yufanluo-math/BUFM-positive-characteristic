import CoreBatch10238
import CoreBatch10215
import CoreBatch00281
import CoreBatch00290
import CoreBatch00250
import CoreBatch00369
import Positive.RawFromSpectrum
import CoreBatch10062


-- FixedDepthCoarse
section



/-! # Descending the same Hecke operators to Iwahori and hyperspecial level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8300000
set_option synthInstance.maxHeartbeats 670000
noncomputable section
namespace BUFM.Control.FixedDepth
open Adeles
universe u

theorem descend_normal {A I X Y D : Type u} [CommGroup D] [MulAction D X] [MulAction D Y]
    {R : Representatives A I} {P : Level A X} {Q : Level A Y} {f : Y → X}
    (hn : R.Normalized Q D) (hf : P.Compatible Q f)
    (he : ∀ d : D, ∀ y, f (d • y) = d • f y) :
    R.Normalized P D := by
  have one (T : Translates A) (d : D) (h : T.Normalized Q d) :
      T.Normalized P d := by
    intro a
    obtain ⟨b,hb,σ,hσ⟩ := h a
    refine ⟨b,?_,σ,fun i ↦ ?_⟩
    · rw [← hf,← hf,hb,he]
    rw [← hf,← hf,hσ,he]
  exact ⟨fun d ↦ one _ d (hn.positive d),fun d i j ↦ one _ d (hn.good d i j)⟩

end BUFM.Control.FixedDepth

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

omit [Fintype J] [DecidableEq J] in
theorem Realization.coarse_map (g : Factors ιw Ω p a) (x : F.X) :
    (F.levels.panel reps).level.forget (g • x) =
      g • (F.levels.panel reps).level.forget x := by
  let Q := (F.levels.panel reps).level
  obtain ⟨v,hv,hw,_⟩ := Q.transport g
  obtain ⟨w,rfl⟩ := Q.full x
  change Q.forget (g • Q.fine w) = g • Q.forget (Q.fine w)
  rw [← hv,Q.compat,Q.compat,hw]

include reps in
theorem Realization.coarse_sites {H : RawHecke I O (F.Y → O)}
    (hp : IsPGroup p Ω) (hy : Formulas R₀ F.QY H) :
    ∃ (Q : Site R₀ O (Factors ιw Ω p a) F.X) (S : Site R₀ O (Factors ιw Ω p a) F.L),
      Q.P = F.QX ∧ S.P = F.QL := by
  let P := F.levels.panel reps
  obtain ⟨K,hK⟩ := hy.descend P.fine_map (F.ordinaryX.factored.level.effective reps)
  obtain ⟨M,hM⟩ := hK.descend P.coarse_map (F.ordinaryL.factored.level.effective reps)
  have h := F.ordinaryY.factored.level.diamonds reps F.ordinaryY.separate F.levels.diamonds
  have hx := descend_normal h P.fine_map P.cover.equivariant
  have hl := descend_normal hx P.coarse_map (F.coarse_map reps)
  obtain ⟨D,_⟩ := F.levels.deck.cover (factors_pgroup hp)
  exact ⟨⟨F.QX,K,hK,hx,F.freedom reps hp⟩,⟨F.QL,M,hM,hl,D.free⟩,rfl,rfl⟩

abbrev withoutQ (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω) :
    B.beforeQ →* Factors ιw Ω p a :=
  B.χ.comp (Subgroup.inclusion (show B.beforeQ ≤ B.U from inf_le_left))

omit [Fintype J] [DecidableEq J] in
theorem withoutQ_onto (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω) :
    Function.Surjective B.withoutQ := by
  intro d
  obtain ⟨u,h,hq⟩ := B.away d
  have hq' : B.q.proj u.val ∈ iw B.places ι := hq.symm ▸ (iw B.places ι).one_mem
  exact ⟨⟨u.val,u.prop,hq'⟩,h⟩

omit [Fintype J] [DecidableEq J] in
theorem withoutQ_kernel (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω) :
    kernelGroup B.withoutQ = B.UX := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨kernel_mem (χ:=B.χ) ⟨u.val,u.prop.1⟩ hu,u.prop.2⟩
  rintro _ ⟨⟨u,hu,rfl⟩,hq⟩
  exact kernel_mem (χ:=B.withoutQ) ⟨u.val,u.prop,hq⟩ hu

include reps in
theorem Realization.withoutQ_action (u : B.beforeQ) (y : M₀) :
    F.QX.π (T₀.translate u.val y) = B.withoutQ u • F.QX.π y := by
  let P := F.levels.panel reps
  rw [← P.fine_map,← P.fine_map,F.totalQ_action B,P.cover.equivariant,P.cover.invariant]
  rfl

end BUFM.Control.Cover.AuxiliarySubgroups
end

end


-- AnyAuxCharacter
section




/-! # Adjoining a finite quotient at auxiliary places to any ordinary ray -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

/-- Translation by the inverse of the local representative gives the
positive action of the corresponding diagonal class. -/
def character (e : T.Part G) (χ : U →* Γ) (δ : K →* Δ) (m : Γ × Δ ≃* Λ) :
    e.refineAt U K →* Λ :=
  let f := χ.comp (Subgroup.inclusion (show e.refineAt U K ≤ U from inf_le_left))
  let g := (e.proj.comp (e.refineAt U K).subtype).codRestrict K (fun z ↦ z.prop.2)
  m.toMonoidHom.comp (f.prod (δ.comp g)⁻¹)

theorem value (u : e.refineAt U K) :
    character e χ δ m u =
      m (χ ⟨u.val,u.prop.1⟩,(δ ⟨e.proj u.val,u.prop.2⟩)⁻¹) := rfl

theorem kernel :
    kernelGroup (character e χ δ m) = e.refineAt (kernelGroup χ) (kernelGroup δ) := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    change character e χ δ m u = 1 at hu
    rw [value,← map_one m] at hu
    have hs := m.injective hu
    exact ⟨kernel_mem (χ:=χ) ⟨u.val,u.prop.1⟩ (congrArg Prod.fst hs),
      kernel_mem (χ:=δ) ⟨e.proj u.val,u.prop.2⟩ (inv_eq_one.mp (congrArg Prod.snd hs))⟩
  rintro _ ⟨⟨w,hw,rfl⟩,h⟩
  obtain ⟨z,hz,he⟩ := h
  change z.val = e.proj w.val at he
  let u : e.refineAt U K := ⟨w.val,w.prop,show e.proj w.val ∈ K from he ▸ z.prop⟩
  have hq : (⟨e.proj u.val,u.prop.2⟩ : K) = z := Subtype.ext he.symm
  refine kernel_mem u ?_
  rw [value,hq]
  change m (χ w,(δ z)⁻¹) = 1
  rw [show χ w = 1 from hw,show δ z = 1 from hz,inv_one]
  exact map_one m

def Kills (T : CompactPoints A) {U : Subgroup T.H} (χ : U →* Γ) : Prop :=
  ∀ (u : U) (a : A), T.translate u.val a = a → χ u = 1

theorem kills (h : Kills T χ)
    (hq : ∀ (u : U) (hg : e.proj u.val ∈ K) (a : A), T.translate u.val a = a →
      δ ⟨_,hg⟩ = 1) : Kills T (character e χ δ m) := by
  intro u a hu
  have hδ : δ ⟨e.proj u.val,u.prop.2⟩ = 1 := hq ⟨u.val,u.prop.1⟩ u.prop.2 a hu
  rw [value,h _ a hu,hδ,inv_one]
  exact map_one m

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.kernel
#print axioms BUFM.Control.FixedDepth.AnyAux.kills

end


-- AnyAuxLifts
section


/-! # Simultaneous supported lifts for old, ordinary and auxiliary characters -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

def Liftable (c : T.Part C.GroupAt) (χ : U →* Γ) (R : Representatives A I) : Prop :=
  ∀ d, ∃ u : U, χ u = d ∧ C.UnitsAt (c.proj u.val)⁻¹ ∧
    ∀ i j k a, (R.good i j).move k (T.translate u.val a) =
      T.translate u.val ((R.good i j).move k a)

theorem liftable_old (hs : SupportedUnits e c χ R) : Liftable c χ R := by
  intro d
  obtain ⟨u,hχ,_,hc,hg⟩ := hs d
  exact ⟨u,hχ,hc,fun i j ↦ (hg i j).comm⟩

theorem liftable (hs : SupportedUnits e c χ R) (hc : c.Apart e)
    (hb : Box e (kernelGroup χ) K₀ V) (hk : K ≤ K₀)
    (hl : SharedSubgroup e c W R (kernelGroup χ))
    (hd : Function.Surjective δ) :
    Liftable c (character e χ δ m) R := by
  intro y
  obtain ⟨⟨d,r⟩,rfl⟩ := m.surjective y
  obtain ⟨z,hz⟩ := hd r⁻¹
  obtain ⟨v,hv,hv'⟩ := hb.member ⟨z.val,hk z.prop⟩
  change v.val = e.incl z.val at hv'
  obtain ⟨w,hw,hw',hwc,hwg⟩ := hs d
  have he : e.proj (w*v).val = z.val := by
    rw [Subgroup.coe_mul,map_mul,hw',hv',e.left,one_mul]
  let u : e.refineAt U K := ⟨(w*v).val,(w*v).prop,show e.proj (w*v).val ∈ K from he.symm ▸ z.prop⟩
  have eq : (⟨e.proj u.val,u.prop.2⟩ : K) = z := Subtype.ext he
  refine ⟨u,?_,?_,?_⟩
  · rw [value,eq]
    change m (χ (w*v),(δ z)⁻¹) = _
    rw [map_mul,hw,show χ v = 1 from hv,mul_one,hz,inv_inv]
  · change C.UnitsAt (c.proj (w*v).val)⁻¹
    rw [Subgroup.coe_mul,map_mul,hv',hc,mul_one]
    exact hwc
  intro i j k a
  have hu : u.val = w.val * e.incl z.val := by rw [← hv']; rfl
  rw [hu,T.translate_mul,T.translate_mul,(hwg i j).comm,← e.acts,← e.acts,
    (hl.good i j).outside.comm]

theorem Liftable.onto (h : Liftable c χ R) : Function.Surjective χ := by
  intro d
  obtain ⟨u,hu,_⟩ := h d
  exact ⟨u,hu⟩

theorem Liftable.diamonds [MulAction Γ X] (h : Liftable c χ R)
    (s : R.Separate C.GroupAt)
    (acts : ∀ (u : U) a, P.π (T.translate u.val a) = χ u • P.π a) :
    C.Diamonds R P Γ := by
  intro d
  obtain ⟨t,rfl,hc,hg⟩ := h d
  let v := (c.proj t.val)⁻¹
  refine ⟨v,fun a ↦ v • T.translate t.val a,hc,?_,?_,?_⟩
  · intro g a
    have hu : c.proj (c.incl v*t.val) = 1 := by
      rw [map_mul,c.left]
      exact inv_mul_cancel _
    simp only [c.acts,← translate_mul,← mul_assoc]
    rw [(c.other g _ hu).symm.eq,mul_assoc]
  · intro i j k a
    rw [s,hg]
  · intro a
    rw [inv_smul_smul,acts]

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.liftable
#print axioms BUFM.Control.FixedDepth.AnyAux.Liftable.diamonds

end


-- AnyAuxPoint
section


/-! # The free normalized action on the actual compact quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

theorem free [MulAction Γ X] (h : Kills T χ) (hs : Function.Surjective χ)
    (hl : T.At P (kernelGroup χ))
    (acts : ∀ (u : U) a, P.π (T.translate u.val a) = χ u • P.π a) :
    Free Γ X := by
  letI := T.act
  have fix (a : A) (u : U) (hu : χ u • P.π a = P.π a) : χ u = 1 := by
    obtain ⟨v,hv,he⟩ := (kernel_on_points hl a (T.translate u.val a)).mp
      ((acts u a).trans hu).symm
    change T.translate v.val a = T.translate u.val a at he
    have he' : T.translate (u⁻¹ * v).val a = a := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,T.translate_mul,he,← T.translate_mul,inv_mul_cancel]
      exact one_smul T.H a
    have hz := h _ _ he'
    rw [map_mul,map_inv,hv,mul_one] at hz
    exact inv_eq_one.mp hz
  intro x d b hd
  obtain ⟨a,rfl⟩ := P.onto x
  obtain ⟨u,hu⟩ := hs (b⁻¹*d)
  symm
  apply inv_mul_eq_one.mp
  rw [← hu]
  apply fix a u
  rw [hu,mul_smul,show d • P.π a = b • P.π a from hd,inv_smul_smul]

def HasForms (O : Type u) [CommRing O] (R : Representatives A I) (P : Level A X) :=
  ∃ H : RawHecke I O (X → O), Formulas R P H

theorem point (hl : OrdinaryLevel c W R P (kernelGroup χ))
    (h : Kills T χ) (hs : Liftable c χ R)
    (reps : Lists (allFactors C.N) C.s R.positive) (hf : HasForms O R P) :
    ∃ (_ : MulAction Γ X) (S : Site R O Γ X), S.P = P ∧
      ∃ J : Ray T c S, J.U = U ∧ J.W = W ∧
        ∀ (u : J.U) (v : U), u.val = v.val → J.η u = χ v := by
  obtain ⟨d,hd⟩ := hl.level.kernel_action rfl hs.onto
  obtain ⟨H,hH⟩ := hf
  have hn := hl.factored.level.diamonds reps hl.separate (hs.diamonds hl.separate hd)
  let S : Site R O Γ X := ⟨P,H,hH,hn,free h hs.onto hl.level hd⟩
  let J : Ray T c S := ⟨U,χ,hs.onto,W,hl,hd⟩
  exact ⟨d,S,rfl,J,rfl,rfl,fun _ _ he ↦ congrArg χ (Subtype.ext he)⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.free
#print axioms BUFM.Control.FixedDepth.AnyAux.point

end


-- AnyAuxHecke
section





/-! # The commuting algebra from local spherical components alone -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

open FiniteSpectrum Jacquet Isobaric.Chamber
variable {F : Type u} [Field F] [Algebra O F]
    {W' : T.SmoothPieces F} {M : Submodule F (A → F)}

/-- One unramified constituent at each good factor of every contributing
summand. This statement concerns local representations only. -/
def LocalModels (F : Type u) [Field F] (T : CompactPoints A)
    (U : Subgroup T.H) (R : Representatives A I) : Prop :=
  ∀ {M : Submodule F (A → F)} (a : T.AutomorphicPart M),
    FixSpace (F:=F) (V:=↥M) (a.whole.comp U.subtype) ≠ ⊥ → ∀ i,
      ∃ (ι : Type u) (_ : Fintype ι) (q : ℕ) (w : Fˣ) (z : ι → F)
        (S : SphericalSite T ι q (R.good i)),
        w.val ^ 2 = (q : F) ∧ S.standard U ∧ S.component a w z

theorem scalar [CharZero F] (j₀ : ℂ ≃+* F) (d : LocalModels F T U R) (l : T.At P U)
    (a : T.AutomorphicPart M) {x : X → F} (hx : x ∈ M.comap (pull F P.π))
    (i : I) (k : ℕ) : ∃ b : F, (R.good i k).op P x = b • x := by
  by_cases h : x = 0
  · exact ⟨0,by rw [h,map_zero,zero_smul]⟩
  have hn : M.comap (pull F P.π) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,hx,h⟩
  obtain ⟨ι,_,q,w,z,S,he,hs,hc⟩ := d a (a.contributes l hn) i
  obtain ⟨D⟩ := hc.realizes.model j₀ hs l hn
  refine ⟨labels w z k,?_⟩
  funext y
  have hv := D.eigen he k (show x ∈ _ from hx) (P.sectionAt y)
  rw [P.at_point] at hv
  rw [Translates.op,LinearMap.sum_apply,Finset.sum_apply]
  exact hv

theorem forms [CharZero F] (j₀ : ℂ ≃+* F)
    (hι : Function.Injective (algebraMap O F))
    (hw : ∀ i, T.AutomorphicPart (W'.space i))
    (d : LocalModels F T U R) (l : T.At P U) (h : Effective R P)
    (hc : R.Disjoint) : HasForms O R P := by
  refine ⟨⟨R.positive.op P,fun i j ↦ (R.good i j).op P,?_,?_⟩,
    ⟨h.positive.formula,fun i j ↦ (h.good i j).formula⟩⟩
  · exact fun i j ↦ h.positive.formula.commute (h.good i j).formula
      (fun k m a ↦ congrArg P.π (hc i j k m a))
  intro i k j m x
  let f := (R.good i j).op (O:=F) P
  let g := (R.good k m).op (O:=F) P
  have hfg : iSup (Pieces.restricted P W'.space) ≤
      LinearMap.ker (f.comp g - g.comp f) := by
    refine iSup_le fun a y hy ↦ ?_
    obtain ⟨r,hr⟩ := scalar j₀ d l (hw a) hy i j
    obtain ⟨s,hs⟩ := scalar j₀ d l (hw a) hy k m
    change f y = r • y at hr
    change g y = s • y at hs
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      hr,hs,map_smul,map_smul,hs,hr,smul_smul,smul_smul,mul_comm,sub_self]
  rw [W'.complete l] at hfg
  have hu := hfg (Submodule.mem_top (x:=up O F X x))
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    sub_eq_zero] at hu
  have hi : Function.Injective (up O F X) := fun _ _ he ↦ funext fun y ↦ hι (congrFun he y)
  apply hi
  rw [up_op,up_op,up_op,up_op]
  exact hu

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.scalar
#print axioms BUFM.Control.FixedDepth.AnyAux.forms

end


-- AnyAuxLevels
section


/-! # The three compact quotients and descent from the retained auxiliary level -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

abbrev Orbit (T : CompactPoints A) (U : Subgroup T.H) : Type u :=
  letI := T.act
  MulAction.orbitRel.Quotient U A

abbrev projection (T : CompactPoints A) (U : Subgroup T.H) : Level A (Orbit T U) :=
  letI := T.act
  cosets A U

structure Available (O : Type u) [CommRing O] (c : T.Part C.GroupAt)
    (W : C.Shape) (R : Representatives A I) (U : Subgroup T.H) : Prop where
  level : OrdinaryLevel c W R (projection T U) U
  operators : HasForms O R (projection T U)

theorem Available.descend (h : Available O c W R U) (hv : U ≤ V)
    (l : OrdinaryLevel c W R (projection T V) V)
    (reps : Lists (allFactors C.N) C.s R.positive) :
    Available O c W R V := by
  let f := (projection T V).π ∘ (projection T U).sectionAt
  have hh : (projection T V).Compatible (projection T U) f := by
    intro a
    obtain ⟨u,hu⟩ := (h.level.level.fibre _ _).mp
      ((projection T U).at_point ((projection T U).π a))
    exact (l.level.fibre _ _).mpr ⟨⟨_,hv u.prop⟩,hu⟩
  obtain ⟨H,hH⟩ := h.operators
  exact ⟨l,hH.descend hh (l.factored.level.effective reps)⟩

theorem Available.three {F : Type u} [Field F] [CharZero F] [Algebra O F]
    {W' : T.SmoothPieces F}
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap O F))
    (hw : ∀ i, T.AutomorphicPart (W'.space i))
    (h : SharedSubgroup e c W R U) (hi : e.OpenAt K)
    (hk : e.OpenAt (kernelGroup δ))
    (reps : Lists (allFactors C.N) C.s R.positive)
    (d : LocalModels F T (e.refineAt U (kernelGroup δ)) R) :
    Available O c W R (e.refineAt U (kernelGroup δ)) ∧
    Available O c W R (e.refineAt U K) ∧ Available O c W R U := by
  have hl : SharedLevel e c W R (projection T U) U :=
    ⟨At.from_cosets _ h.opn h.compact,h.primary,h.apart,h.good⟩
  have hY : Available O c W R (e.refineAt U (kernelGroup δ)) := by
    have h₁ := hl.narrow hk
    exact ⟨h₁,forms j₀ hι hw d h₁.level (h₁.factored.level.effective reps)
      (separate_positive reps h₁.separate)⟩
  have hX : Available O c W R (e.refineAt U K) := by
    apply hY.descend _ (hl.narrow hi) reps
    rintro x ⟨hx,hp⟩
    obtain ⟨z,_,he⟩ := hp
    exact ⟨hx,show e.proj x ∈ K from (show z.val = e.proj x from he) ▸ z.prop⟩
  exact ⟨hY,hX,hX.descend inf_le_left hl.original reps⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.Available.descend
#print axioms BUFM.Control.FixedDepth.AnyAux.Available.three

end


-- AnyAuxRegular
section


/-! # Normalized free actions on all three geometrically specified levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 580000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints Common
universe u
variable {A I X O G Γ Δ Λ : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [CommGroup Δ] [CommGroup Λ] {T : CompactPoints A}
    {U V : Subgroup T.H} {K K₀ : Subgroup G} {e : T.Part G} {χ : U →* Γ}
    {δ : K →* Δ} {m : Γ × Δ ≃* Λ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {P : Level A X}

/-- The unreduced subgroup and its quotient, with the physical level
recorded separately so its place-by-place formula remains visible. -/
structure Regular (O : Type u) [CommRing O] (c : T.Part C.GroupAt)
    (W : C.Shape) (R : Representatives A I) (V : Subgroup T.H) (χ : U →* Γ) : Prop where
  data : Available O c W R V
  level : kernelGroup χ = V
  kill : Kills T χ
  supported : Liftable c χ R

theorem Regular.site (h : Regular O c W R V χ)
    (reps : Lists (allFactors C.N) C.s R.positive) :
    ∃ (_ : MulAction Γ (Orbit T V)) (S : Site R O Γ (Orbit T V)),
      S.P = projection T V ∧
      ∃ J : Ray T c S, J.U = U ∧ J.W = W ∧
        ∀ (u : J.U) (v : U), u.val = v.val → J.η u = χ v := by
  have hl : OrdinaryLevel c W R (projection T V) (kernelGroup χ) := by
    rw [h.level]
    exact h.data.level
  exact point hl h.kill h.supported reps h.data.operators

def forget (e : T.Part G) (χ : U →* Γ) (K : Subgroup G) :
    e.refineAt U K →* Γ :=
  χ.comp (Subgroup.inclusion (show e.refineAt U K ≤ U from inf_le_left))

theorem forget_kernel : kernelGroup (forget e χ K) = e.refineAt (kernelGroup χ) K := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨kernel_mem (χ:=χ) ⟨u.val,u.prop.1⟩ hu,u.prop.2⟩
  rintro _ ⟨⟨u,hu,rfl⟩,hq⟩
  exact kernel_mem (χ:=forget e χ K) ⟨u.val,u.prop,hq⟩ hu

theorem Regular.three {F : Type u} [Field F] [CharZero F] [Algebra O F]
    {W' : T.SmoothPieces F}
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap O F))
    (hw : ∀ i, T.AutomorphicPart (W'.space i))
    (hs : SupportedUnits e c χ R) (hc : c.Apart e)
    (hb : Box e (kernelGroup χ) K₀ V) (hle : K ≤ K₀)
    (h : SharedSubgroup e c W R (kernelGroup χ))
    (hd : Function.Surjective δ) (hi : e.OpenAt K) (hk : e.OpenAt (kernelGroup δ))
    (hχ : Kills T χ)
    (hq : ∀ (u : U) (hg : e.proj u.val ∈ K) (a : A), T.translate u.val a = a →
      δ ⟨_,hg⟩ = 1)
    (reps : Lists (allFactors C.N) C.s R.positive)
    (d : LocalModels F T (e.refineAt (kernelGroup χ) (kernelGroup δ)) R)
    (m : Γ × Δ ≃* Λ) :
    Regular O c W R (e.refineAt (kernelGroup χ) (kernelGroup δ)) (character e χ δ m) ∧
    Regular O c W R (e.refineAt (kernelGroup χ) K) (forget e χ K) ∧
    Regular O c W R (kernelGroup χ) χ := by
  obtain ⟨hY,hX,hL⟩ := Available.three j₀ hι hw h hi hk reps d
  refine ⟨⟨hY,kernel,kills hχ hq,liftable hs hc hb hle h hd⟩,
    ⟨hX,forget_kernel,?_,?_⟩,⟨hL,rfl,hχ,liftable_old hs⟩⟩
  · exact fun u a hu ↦ hχ ⟨u.val,u.prop.1⟩ a hu
  intro d
  obtain ⟨u,hu,hq,hc,hg⟩ := hs d
  have hz : e.proj u.val ∈ K := hq.symm ▸ K.one_mem
  exact ⟨⟨u.val,u.prop,hz⟩,hu,hc,fun i j ↦ (hg i j).comm⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.Regular.three
#print axioms BUFM.Control.FixedDepth.AnyAux.Regular.site

end


-- AnyDepthAdelic
section


/-! # The intermediate site is the adelic quotient by the enlarged kernel -/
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

open Adeles.CompactPoints Common
variable {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {e : D.Part C.GroupAt}

theorem Ray.compact [Finite Δ] (J : Ray D e T) :
    IsCompact (J.U : Set D.H) := by
  let u : Δ → J.U := fun d ↦ (J.onto d).choose
  have hu (d : Δ) : J.η (u d) = d := (J.onto d).choose_spec
  have he : (J.U : Set D.H) =
      ⋃ d : Δ, (fun x : D.H ↦ (u d).val * x) '' (kernelGroup J.η : Set D.H) := by
    ext x
    constructor
    · intro hx
      let a : J.U := ⟨x,hx⟩
      let d := J.η a
      refine Set.mem_iUnion.mpr ⟨d,_,kernel_mem ((u d)⁻¹ * a) ?_,?_⟩
      · rw [map_mul,map_inv,hu,inv_mul_cancel]
      exact mul_inv_cancel_left _ _
    intro hx
    obtain ⟨d,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    exact J.U.mul_mem (u d).prop (included (T:=D) (χ:=J.η) rfl hy)
  rw [he]
  exact isCompact_iUnion (fun d ↦ J.localLevel.level.compact.image
    (continuous_const.mul continuous_id))

namespace Cut
variable (B : Cut T q) (J : Ray D e T)

theorem acts (u : J.U) (a : A) :
    B.site.P.π (D.translate u.val a) = q (J.η u) • B.site.P.π a := by
  rw [← B.compatible,J.acts,B.orbit.equiv,B.compatible]

theorem fibre (a b : A) :
    B.site.P.π a = B.site.P.π b ↔
      ∃ u : J.U, q (J.η u) = 1 ∧ D.translate u.val a = b := by
  constructor
  · intro hab
    obtain ⟨d,hd⟩ := B.orbit.fibre (T.P.π a) (T.P.π b) (by
      rw [B.compatible,B.compatible,hab])
    obtain ⟨u,hu⟩ := J.onto d.val
    have ht : T.P.π (D.translate u.val a) = T.P.π b := by
      rw [J.acts,hu,hd]
    obtain ⟨⟨_,g,hg,rfl⟩,he⟩ := (J.localLevel.level.fibre _ _).mp ht
    refine ⟨g*u,?_,?_⟩
    · rw [map_mul,show J.η g = 1 from hg,one_mul,hu]
      exact d.prop
    rw [Subgroup.coe_mul,translate_mul]
    exact he
  rintro ⟨u,hu,rfl⟩
  rw [B.acts J,hu,one_smul]

theorem at_kernel [Finite Δ] : D.At B.site.P (kernelGroup (q.comp J.η)) := by
  have h : kernelGroup J.η ≤ kernelGroup (q.comp J.η) := by
    rintro _ ⟨x,hx,rfl⟩
    exact kernel_mem x (by rw [MonoidHom.comp_apply,show J.η x = 1 from hx,map_one])
  have ho := Subgroup.isOpen_mono h J.localLevel.level.opn
  have hc := J.compact.of_isClosed_subset
    ((kernelGroup (q.comp J.η)).isClosed_of_isOpen ho)
    (included (T:=D) (χ:=q.comp J.η) rfl)
  refine ⟨ho,hc,?_⟩
  intro x y
  change B.site.P.π (D.point x) = B.site.P.π (D.point y) ↔ _
  rw [B.fibre J]
  constructor
  · rintro ⟨u,hu,he⟩
    rw [translate_point,D.point.injective.eq_iff] at he
    exact ⟨⟨_,kernel_mem u hu⟩,he⟩
  rintro ⟨⟨_,u,hu,rfl⟩,he⟩
  refine ⟨u,hu,?_⟩
  rw [translate_point,D.point.injective.eq_iff]
  exact he

end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyLink
section




/-! # Specialization to a prescribed adelic diagonal quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} {Δ X : ℕ → Type u} [∀ i, CommGroup (Δ i)]
    [∀ i, Finite (Δ i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, MulAction (Δ i) (X i)] {L : GoodLabels I O}
    {S : ∀ i, Site R O (Δ i) (X i)}
    {φ : ∀ i, MonoidAlgebra O (Δ (i+1)) →+* MonoidAlgebra O (Δ i)}
    {f : ∀ i, (S (i+1)).M L →ₛₗ[φ i] (S i).M L}
    {W : Type u} [CommRing W] {e : W ≃+* scalars (R := fun j ↦ MonoidAlgebra O (Δ j)) φ}
    {Γ : Type u} [CommGroup Γ] [Finite Γ] {i : ℕ} {q : Δ i →* Γ}

def QuotientValue {W B M N : Type u} [CommRing W] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module W M] [Module B N]
    {α : W →+* B} (z : M →ₛₗ[α] N) : Prop :=
  Function.Surjective α ∧ Function.Surjective z ∧
  LinearMap.ker z = RingHom.ker α • (⊤ : Submodule W M) ∧
  InverseBases.Specialization z ∧ Module.Finite B N ∧ Module.Free B N

def Evaluates (L : GoodLabels I O) (S : ∀ i, Site R O (Δ i) (X i))
    (φ : ∀ i, MonoidAlgebra O (Δ (i+1)) →+* MonoidAlgebra O (Δ i))
    (f : ∀ i, (S (i+1)).M L →ₛₗ[φ i] (S i).M L)
    (e : W ≃+* scalars (R := fun j ↦ MonoidAlgebra O (Δ j)) φ) (i : ℕ) {q : Δ i →* Γ} (B : Cut (S i) q) : Prop :=
  letI := Module.compHom (sections (R := fun j ↦ MonoidAlgebra O (Δ j)) (M := fun j ↦ (S j).M L) φ f) e.toRingHom
  QuotientValue (W:=W) (B:=MonoidAlgebra O Γ) (M:=sections (R := fun j ↦ MonoidAlgebra O (Δ j)) (M := fun j ↦ (S j).M L) φ f)
    (N:=B.site.M L) (α:=(mapDomainRingHom O q).comp ((atRing (R := fun j ↦ MonoidAlgebra O (Δ j)) φ i).comp e.toRingHom))
    (InverseBases.through (InverseBases.evaluate (R := fun j ↦ MonoidAlgebra O (Δ j)) (M := fun j ↦ (S j).M L) (f:=f) e i) (B.sum L))

theorem Cut.evaluates (B : Cut (S i) q) (hq : Function.Surjective q)
    (h : Over (R := fun j ↦ MonoidAlgebra O (Δ j)) (M := fun j ↦ (S j).M L) φ f e) :
    Evaluates L S φ f e i B :=
  h.specialize i (map_onto O hq) (B.onto L) (B.ker L)

open Adeles.CompactPoints Common
variable {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {b : D.Part C.GroupAt}

theorem Ray.specialize (J : Ray D b (S i))
    (reps : Lists (allFactors C.N) C.s R.positive)
    (q : Δ i →* Γ) (hq : Function.Surjective q)
    (h : Over (R := fun j ↦ MonoidAlgebra O (Δ j)) (M := fun j ↦ (S j).M L) φ f e) :
    ∃ B : Cut (S i) q, D.At B.site.P (kernelGroup (q.comp J.η)) ∧
      Evaluates L S φ f e i B := by
  obtain ⟨B⟩ := J.cut reps q hq
  exact ⟨B,B.at_kernel J,B.evaluates hq h⟩
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Ray.specialize




end


-- AnyDepthNext
section


/-! # Obtaining all quotient sites directly from the existing tower -/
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

open Adeles.CompactPoints Common
variable {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {e : D.Part C.GroupAt}

theorem matching_here {P : Level A X} {Q : Level A Y}
    (h : Lowering R P Q) : Matched R.positive P P := by
  induction h with
  | one a hm =>
    intro x y e
    obtain ⟨σ,hσ⟩ := hm _ _ e
    refine ⟨σ,fun i ↦ ?_⟩
    rw [← a,← a,hσ i]
  | join _ _ _ left _ => exact left

theorem Ray.effective (J : Ray D e S) (B : Link S T q) : Effective R S.P :=
  ⟨matching_here B.depth,fun i j ↦ (J.localLevel.factored.level.good i j).matching⟩

/-- Use any next transition in a given tower. No positive list, operators
on an intermediate site or further arithmetic data have to be supplied. -/
theorem Ray.cut_from_link [Finite X] (J : Ray D e S) (B : Link S T q)
    {Ω : Type u} [CommGroup Ω] (r : Γ →* Ω) (hr : Function.Surjective r) :
    Nonempty (Cut S r) :=
  FixedDepth.cut S (J.effective B) r hr



end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Ray.cut_from_link

end


-- AnyGlobalTransfer
section


/-! # Integral transfer between two prescribed quotient sites -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 510000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}
    [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
attribute [local instance] Cut.finKer

/-- Both sites, including their actions and their Hecke operators, are
given in advance. The two maps are specified on actual functions. -/
def Site.IntegralTransfer (S : Site R O Γ X) (T : Site R O Δ Y) (q : Δ →* Γ) : Prop :=
  ∃ B : Orbit q X Y, S.P.Compatible T.P B.π ∧
    ∀ L : GoodLabels I O,
      ∃ (f : T.M L →ₛₗ[mapDomainRingHom O q] S.M L) (g : S.M L →ₗ[O] T.M L),
        Function.Surjective f ∧
        LinearMap.ker f = RingHom.ker (mapDomainRingHom O q) •
          (⊤ : Submodule (MonoidAlgebra O Δ) (T.M L)) ∧
        (∀ x z, S.values L (f x) z =
          ∑ d : q.ker, T.values L x (d.val • B.lift z)) ∧
        (∀ x, T.values L (g x) = pull O B.π (S.values L x)) ∧
        Function.Injective g ∧
        (∀ x : T.M L, x ∈ LinearMap.range g ↔ ∀ d : q.ker, of O Δ d.val • x = x) ∧
        (∀ x, g (f x) = ∑ d : q.ker, of O Δ d.val • x) ∧
        (∀ x, f (g x) = Nat.card q.ker • x)

theorem Site.integral_transfer (B : Orbit q X Y) (h : S.P.Compatible T.P B.π)
    (he : Effective R S.P) : S.IntegralTransfer T q := by
  let C : Cut T q := ⟨X,S,B,h,he⟩
  exact ⟨B,h,fun L ↦ ⟨C.sum L,C.back L,C.onto L,C.ker L,C.sum_at L,C.values_back L,
    C.injective L,C.back_range L,C.back_sum L,C.sum_back L⟩⟩

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Site.integral_transfer

end


-- AnyGlobalRays
section


/-! # Comparison of retained characters on two actual quotient sites -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 510000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I Ξ Ψ : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] [CommGroup Ξ] [CommGroup Ψ]
    {σ : Γ →* Ξ} {τ : Δ →* Ψ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}
    [Finite Ξ] [Finite Ψ]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {e : D.Part C.GroupAt}

theorem Cut.across_rays (J : Ray D e S) (K : Ray D e T)
    (U : Cut S σ) (V : Cut T τ) (q : Ψ →* Ξ) (hτ : Function.Surjective τ)
    (hu : J.U = K.U)
    (hη : ∀ (u : J.U) (v : K.U), u.val = v.val → σ (J.η u) = q (τ (K.η v))) :
    U.site.IntegralTransfer V.site q := by
  letI := D.act
  let χ := τ.comp K.η
  have h : Kernel U.site.P (q.comp χ) := by
    intro a b
    rw [U.fibre J]
    constructor
    · rintro ⟨u,he,hb⟩
      let v : K.U := ⟨u.val,hu ▸ u.prop⟩
      exact ⟨v,(hη u v rfl).symm.trans he,hb⟩
    rintro ⟨v,he,hb⟩
    let u : J.U := ⟨v.val,hu.symm ▸ v.prop⟩
    exact ⟨u,(hη u v rfl).trans he,hb⟩
  have k : Kernel V.site.P χ := V.fibre K
  have r : Realizes U.site.P (q.comp χ) := by
    intro v a
    let u : J.U := ⟨v.val,hu.symm ▸ v.prop⟩
    change q (τ (K.η v)) • U.site.P.π a = _
    rw [← hη u v rfl]
    exact (U.acts J u a).symm
  have s : Realizes V.site.P χ := fun v a ↦ (V.acts K v a).symm
  obtain ⟨B,hB⟩ := from_characters χ (hτ.comp K.onto) h k r s
  exact Site.integral_transfer B hB U.effective

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Cut.across_rays

end


-- AnyGlobalUncut
section


/-! # The original ray as the identity specialization -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 510000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}
    [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
open Adeles.CompactPoints Common
variable {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {e : D.Part C.GroupAt}

def Ray.uncut (J : Ray D e S)
    (reps : Lists (allFactors C.N) C.s R.positive) :
    Cut S (MonoidHom.id Γ) where
  X := X
  site := S
  orbit := ⟨id,id,fun _ ↦ rfl,fun _ _ ↦ rfl,
    fun x _ h ↦ ⟨1,(one_smul Γ x).trans h⟩⟩
  compatible := fun _ ↦ rfl
  effective := J.localLevel.factored.level.effective reps

abbrev dropAux (G Ω Δ : Type u) [CommGroup G] [CommGroup Ω] [CommGroup Δ] :
    G × Ω × Δ →* G × Ω :=
  (MonoidHom.id G).prodMap (MonoidHom.fst Ω Δ)

/-- Transfer on the given two sites, and on every commutative square
of finite specializations, including every simultaneous unit quotient. -/
def Site.AuxTransfer {G Ω : Type u} [CommGroup G] [Finite G] [CommGroup Ω] [Finite Ω]
    [MulAction (G × Ω) X] [MulAction (G × Ω × Δ) Y]
    (S : Site R O (G × Ω) X) (T : Site R O (G × Ω × Δ) Y) : Prop :=
  S.IntegralTransfer T (dropAux G Ω Δ) ∧
    ∀ {Ξ Ψ : Type u} [CommGroup Ξ] [CommGroup Ψ] [Finite Ξ] [Finite Ψ]
      {σ : G × Ω →* Ξ} {τ : G × Ω × Δ →* Ψ} (q : Ψ →* Ξ),
      Function.Surjective τ → (∀ x y d, σ (x,y) = q (τ (x,y,d))) →
      ∀ (U : Cut S σ) (V : Cut T τ), U.site.IntegralTransfer V.site q

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Ray.uncut

end


-- AnySpecializationChangeCut
section



/-! # Transitions between two concrete finite diagonal quotients

Compatibility is tested on group elements at just one common refinement.
The two quotient maps of modules are the given finite summations.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Control.FixedDepth.Cut
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 870000

variable {O B C : Type u} [CommRing O] [CommGroup B] [CommGroup C]
    {Δ : ℕ → Type u} [∀ i, CommGroup (Δ i)] {i j k : ℕ}
    (d : ∀ i, Δ (i+1) →* Δ i)
    {q : Δ i →* B} {r : Δ j →* C} {c : B →* C}

/-- Read a quotient at a higher finite stage. -/
def seenAt (q : Δ i →* B) (hik : i ≤ k) : Δ k →* B :=
  Nat.leRecOn (C:=fun t ↦ Δ t →* B) hik (fun {t} a ↦ a.comp (d t)) q

theorem scalar_seenAt (q : Δ i →* B) (hik : i ≤ k)
    (a : scalars (R:=fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ mapDomainRingHom O (d i))) :
    mapDomainRingHom O (seenAt d q hik) (a.1 k) = mapDomainRingHom O q (a.1 i) := by
  induction k, hik using Nat.le_induction with
  | base => unfold seenAt; rw [Nat.leRecOn_self]
  | succ k hk ih =>
    unfold seenAt
    rw [Nat.leRecOn_succ hk]
    have he : mapDomainRingHom O ((seenAt d q hk).comp (d k)) (a.1 (k+1)) =
        mapDomainRingHom O (seenAt d q hk) (mapDomainRingHom O (d k) (a.1 (k+1))) :=
      Finsupp.mapDomain_comp (f:=d k) (g:=seenAt d q hk) (v:=(a.1 (k+1) : Δ (k+1) →₀ O))
    exact he.trans ((congrArg (mapDomainRingHom O (seenAt d q hk)) (a.2 k)).trans ih)

theorem scalar_factor (hik : i ≤ k) (hjk : j ≤ k)
    (hc : ∀ x : Δ k, c (seenAt d q hik x) = seenAt d r hjk x)
    (a : scalars (R:=fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ mapDomainRingHom O (d i))) :
    mapDomainRingHom O c (mapDomainRingHom O q (a.1 i)) = mapDomainRingHom O r (a.1 j) := by
  have eq : c.comp (seenAt d q hik) = seenAt d r hjk := MonoidHom.ext hc
  rw [← scalar_seenAt d q hik a,← scalar_seenAt d r hjk a,← eq]
  exact Finsupp.mapDomain_comp.symm

variable {A I W : Type u} [CommRing W] {R : Representatives A I}
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [Finite B] [Finite C]
    [∀ i, Finite (Δ i)] {X : ℕ → Type u}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, MulAction (Δ i) (X i)]
    (L : GoodLabels I O) (S : ∀ i, Site R O (Δ i) (X i))
    (D : ∀ i, Link (S i) (S (i+1)) (d i))
    {e : W ≃+* scalars (R:=fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ mapDomainRingHom O (d i))}

/-- Apply the general change of quotient to the actual ordinary summation
maps on the two cuts. The source ring is the given presentation W. -/
theorem changeAt
    (H : Over (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L) e)
    (U : Cut (S i) q) (V : Cut (S j) r) (hq : Function.Surjective q)
    (hr : Function.Surjective r) (hik : i ≤ k) (hjk : j ≤ k)
    (hc : ∀ x : Δ k, c (seenAt d q hik x) = seenAt d r hjk x) :
    let Z := sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L)
    Module.Finite (MonoidAlgebra O B) (U.site.M L) ∧ Module.Free (MonoidAlgebra O B) (U.site.M L) ∧
    Module.Finite (MonoidAlgebra O C) (V.site.M L) ∧ Module.Free (MonoidAlgebra O C) (V.site.M L) ∧
    Function.Surjective (mapDomainRingHom O c) ∧
    ∃ h : U.site.M L →ₛₗ[mapDomainRingHom O c] V.site.M L,
      (∀ x : Z, h (U.sum L (x.1 i)) = V.sum L (x.1 j)) ∧
      (∀ t : U.site.M L →ₛₗ[mapDomainRingHom O c] V.site.M L,
        (∀ x : Z, t (U.sum L (x.1 i)) = V.sum L (x.1 j)) → t = h) ∧
      Function.Surjective h ∧
      LinearMap.ker h = RingHom.ker (mapDomainRingHom O c) •
        (⊤ : Submodule (MonoidAlgebra O B) (U.site.M L)) ∧ Specialization h :=
  H.change (map_onto O hq) (U.onto L) (U.ker L) (map_onto O hr) (V.onto L) (V.ker L)
    (scalar_factor d hik hjk hc)

end BUFM.Control.FixedDepth.Cut
end

#print axioms BUFM.Control.FixedDepth.Cut.scalar_factor
#print axioms BUFM.Control.FixedDepth.Cut.changeAt

end


-- AnySpecializationGeometricValues
section



/-! # The fibre sum represented by a change of lower depth

Read the value on a translated adelic point at a common refinement. The
inverse pullback in each ordinary transition disappears after this evaluation.
The remaining sums over successive kernels combine without a degree factor.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} (L : GoodLabels I O)
attribute [local instance] Cut.finKer

section
variable {G F X Y : Type u} [CommGroup G] [CommGroup F] [Finite G] [Finite F]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MulAction G Y] [MulAction F X] {q : G →* F}
    {S : Site R O F X} {T : Site R O G Y}

/-- The ordinary change of lower level is inverse pullback. -/
theorem Link.transition_over (B : Link S T q) (x : T.M L) (δ : G) (a : A) :
    S.values L (B.transition L x) (q δ • S.P.π a) =
      ∑ b : q.ker, T.values L x ((b.val * δ) • T.P.π a) := by
  have hp : B.middle.values L (B.drop L x) = pull O B.map (S.values L (B.transition L x)) := by
    have he := Site.values_raise (S:=S) (N:=B.middle) L B.over B.equiv (B.transition L x)
    change B.middle.values L ((B.change L).symm (B.change L (B.drop L x))) = _ at he
    rwa [LinearEquiv.symm_apply_apply] at he
  have hv : B.map (B.orbit.π (δ • T.P.π a)) = q δ • S.P.π a := by
    rw [B.orbit.equiv,B.forget,B.equiv,B.over]
  rw [← hv]
  refine (congrFun hp (B.orbit.π (δ • T.P.π a))).symm.trans ?_
  rw [Cut.drop_values B L x,B.orbit.sum_over]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (T.values L x) (mul_smul _ _ _).symm
end

namespace Cut
variable {B C : Type u} [CommGroup B] [CommGroup C]
    {Δ : ℕ → Type u} [∀ i, CommGroup (Δ i)] {i j k : ℕ}
    (d : ∀ i, Δ (i+1) →* Δ i) {q : Δ i →* B} {r : Δ j →* C} {c : B →* C}

theorem seenAt_step (q : Δ i →* B) (hik : i ≤ k) (hik' : i ≤ k + 1) (x : Δ (k+1)) :
    seenAt d q hik (d k x) = seenAt d q hik' x := by
  unfold seenAt
  rw [Nat.leRecOn_succ hik]
  rfl

theorem seenAt_surjective (hd : ∀ t, Function.Surjective (d t))
    (hq : Function.Surjective q) (hik : i ≤ k) : Function.Surjective (seenAt d q hik) := by
  induction k, hik using Nat.le_induction with
  | base => unfold seenAt; rwa [Nat.leRecOn_self]
  | succ k hk ih =>
    intro z
    obtain ⟨b,rfl⟩ := ih z
    obtain ⟨x,rfl⟩ := hd k b
    exact ⟨x,(seenAt_step d q hk _ x).symm⟩

variable [Finite B] [Finite C] [∀ i, Finite (Δ i)]
    {X : ℕ → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, MulAction (Δ i) (X i)] {S : ∀ i, Site R O (Δ i) (X i)}
    (D : ∀ i, Link (S i) (S (i+1)) (d i))

/-- Evaluate a cut on the i-th component of a coherent section by a single
finite summation on the k-th component. All translates are allowed. -/
theorem values_refined (U : Cut (S i) q) (hd : ∀ t, Function.Surjective (d t))
    (x : ∀ t, (S t).M L) (hx : ∀ t, (D t).transition L (x (t+1)) = x t)
    (a : A) (hik : i ≤ k) (δ : Δ k) :
    U.site.values L (U.sum L (x i)) (seenAt d q hik δ • U.site.P.π a) =
      ∑ b : (seenAt d q hik).ker, (S k).values L (x k) ((b.val * δ) • (S k).P.π a) := by
  induction k, hik using Nat.le_induction with
  | base =>
    unfold seenAt
    rw [Nat.leRecOn_self,← U.transition_eq L]
    exact U.link.transition_over L _ _ _
  | succ k hk ih =>
    let u := seenAt d q hk
    let v := seenAt d q (Nat.le_succ_of_le hk)
    let lift : u.ker → Δ (k+1) := fun b ↦ (hd k b.val).choose
    have hl (b : u.ker) : d k (lift b) = b.val := (hd k b.val).choose_spec
    have hs (y : Δ (k+1)) : u (d k y) = v y := seenAt_step d q hk _ _
    rw [← hs,ih]
    symm
    refine (Orbit.sum_kernel (q:=d k) (r:=u) (s:=v) hs
      (fun z ↦ (S (k+1)).values L (x (k+1)) ((z * δ) • (S (k+1)).P.π a)) lift hl).trans ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ht := (D k).transition_over L (x (k+1)) (lift b * δ) a
    rw [hx,map_mul,hl] at ht
    refine Eq.trans ?_ ht.symm
    exact Finset.sum_congr rfl fun z _ ↦ congrArg ((S (k+1)).values L (x (k+1)))
      (congrArg (fun g ↦ g • (S (k+1)).P.π a) (mul_assoc z.val (lift b) δ))

end Cut
end BUFM.Control.FixedDepth
end

#print axioms BUFM.Control.FixedDepth.Link.transition_over
#print axioms BUFM.Control.FixedDepth.Cut.values_refined

end


-- AnySpecializationGeometric
section



/-! # A change of finite quotient is actual summation at adelic points

The two quotients may be presented in either order and at unrelated depths.
A factorization of the group maps at one common finite stage suffices.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace BUFM.Control.FixedDepth.Cut
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u

variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} (L : GoodLabels I O)
    {B C : Type u} [CommGroup B] [CommGroup C] [Finite B] [Finite C]
attribute [local instance] Cut.finKer

section
variable {G F X Y : Type u} [CommGroup G] [CommGroup F]
    [MulAction G X] [MulAction F Y] {u : G →* B} {v : F →* C}
    {T : Site R O G X} {T' : Site R O F Y} (c : B →* C)
    (U : Cut T u) (V : Cut T' v)

/-- A condition on actual functions on adelic cosets, without an assumed
linearity or any choice of basis. -/
def IsFibreSum (h : U.site.M L → V.site.M L) : Prop :=
  ∀ y a, V.site.values L (h y) (V.site.P.π a) =
    ∑ b : c.ker, U.site.values L y (b.val • U.site.P.π a)

theorem IsFibreSum.unique {h t : U.site.M L → V.site.M L}
    (hh : IsFibreSum L c U V h) (ht : IsFibreSum L c U V t) : t = h := by
  funext y
  apply V.site.values_injective L
  funext z
  obtain ⟨a,rfl⟩ := V.site.P.onto z
  exact (ht y a).trans (hh y a).symm

end

variable {Δ : ℕ → Type u} [∀ i, CommGroup (Δ i)] [∀ i, Finite (Δ i)] {i j k : ℕ}
    (d : ∀ i, Δ (i+1) →* Δ i) {q : Δ i →* B} {r : Δ j →* C} {c : B →* C}
    {X : ℕ → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, MulAction (Δ i) (X i)] {S : ∀ i, Site R O (Δ i) (X i)}
    (D : ∀ i, Link (S i) (S (i+1)) (d i))
    {W : Type u} [CommRing W]
    {e : W ≃+* scalars (R:=fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ mapDomainRingHom O (d i))}
    (H : Over (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L) e)
    (U : Cut (S i) q) (V : Cut (S j) r)
    (hd : ∀ t, Function.Surjective (d t)) (hq : Function.Surjective q)
    (hr : Function.Surjective r) (hik : i ≤ k) (hjk : j ≤ k)
    (hc : ∀ x : Δ k, c (seenAt d q hik x) = seenAt d r hjk x)

include hd hq hc in
theorem sum_on_sections (x : ∀ t, (S t).M L) (hx : ∀ t, (D t).transition L (x (t+1)) = x t)
    (a : A) :
    V.site.values L (V.sum L (x j)) (V.site.P.π a) =
      ∑ b : c.ker, U.site.values L (U.sum L (x i)) (b.val • U.site.P.π a) := by
  have ho := seenAt_surjective d hd hq hik
  let lift : c.ker → Δ k := fun b ↦ (ho b.val).choose
  have hl (b : c.ker) : seenAt d q hik (lift b) = b.val := (ho b.val).choose_spec
  have hv := values_refined L d D V hd x hx a hjk 1
  simp only [map_one,one_smul,mul_one] at hv
  refine hv.trans ((Orbit.sum_kernel (q:=seenAt d q hik) (r:=c) (s:=seenAt d r hjk) hc
      (fun z ↦ (S k).values L (x k) (z • (S k).P.π a)) lift hl).trans ?_)
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hu := values_refined L d D U hd x hx a hik (lift b)
  rw [hl] at hu
  exact hu.symm

include H hd hq hc in
/-- The compatibility used to define the algebraic change is equivalent to
the finite sum formula, including for maps given independently. -/
theorem compatible_iff_sum (h : U.site.M L → V.site.M L) :
    (∀ x : sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L),
      h (U.sum L (x.1 i)) = V.sum L (x.1 j)) ↔ IsFibreSum L c U V h := by
  constructor
  · intro hm y a
    obtain ⟨z,rfl⟩ := U.onto L y
    obtain ⟨x,rfl⟩ := (H.2.2 i).2.1 z
    change V.site.values L (h (U.sum L (x.1 i))) (V.site.P.π a) = _
    rw [hm]
    exact sum_on_sections L d D U V hd hq hik hjk hc x.1 x.2 a
  · intro ht x
    apply V.site.values_injective L
    funext z
    obtain ⟨a,rfl⟩ := V.site.P.onto z
    exact (ht _ a).trans (sum_on_sections L d D U V hd hq hik hjk hc x.1 x.2 a).symm

include H hd hq hr hc in
/-- The unique change between the two evaluations is the geometric sum.
It is surjective and gives the tensor equivalence and scalar kernel. -/
theorem geometricChange :
    let Z := sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L)
    Module.Finite (MonoidAlgebra O B) (U.site.M L) ∧ Module.Free (MonoidAlgebra O B) (U.site.M L) ∧
    ∃ h : U.site.M L →ₛₗ[mapDomainRingHom O c] V.site.M L,
      (∀ x : Z, h (U.sum L (x.1 i)) = V.sum L (x.1 j)) ∧
      (∀ t : U.site.M L →ₛₗ[mapDomainRingHom O c] V.site.M L,
        (∀ x : Z, t (U.sum L (x.1 i)) = V.sum L (x.1 j)) → t = h) ∧
      IsFibreSum L c U V h ∧
      (∀ t : U.site.M L → V.site.M L, IsFibreSum L c U V t → t = ⇑h) ∧
      QuotientValue h := by
  obtain ⟨hu,hu',hv,hv',hs,h,hm,unique,ho,hk,ht⟩ :=
    changeAt d L S D H U V hq hr hik hjk hc
  have hsum := (compatible_iff_sum L d D H U V hd hq hik hjk hc h).mp hm
  exact ⟨hu,hu',h,hm,unique,hsum,fun _ t ↦ IsFibreSum.unique L c U V hsum t,hs,ho,hk,ht,hv,hv'⟩

end BUFM.Control.FixedDepth.Cut
end
#print axioms BUFM.Control.FixedDepth.Cut.sum_on_sections
#print axioms BUFM.Control.FixedDepth.Cut.compatible_iff_sum
#print axioms BUFM.Control.FixedDepth.Cut.geometricChange

end
