import Lean
import Verify





/-!
# Determinant twists on the simple classes of a fixed parabolic classification

The first argument compares two filtrations through their intersections.
Specializing to normalized induction proves compatibility on every two-block
product and on every choice of coordinates of an irreducible representation.
-/

noncomputable section
namespace BUFM.TwistedSeries
open Jacquet Module
universe u
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 340000

variable {F G V W A B : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    {π : G →* Module.End F V} {τ : G →* Module.End F W} {σ : G →* Module.End F A}
    {ρ : G →* Module.End F B} {c : G → Fˣ}
    {l h : Submodule F V} {n m : ℕ}

section

/-- Read the two endpoints of a simple factor on the whole space.
The extension outside the upper subspace carries no condition. -/
structure Read (π : G →* Module.End F V) (c : G → Fˣ) (l h : Submodule F V)
    (σ : G →* Module.End F A) where
  f : V →ₗ[F] A
  onto : ∀ a, ∃ x ∈ h, f x = a
  zero : ∀ x ∈ h, f x = 0 ↔ x ∈ l
  action : ∀ (g : G) (x : V), x ∈ h → σ g (f x) = (c g).val • f (π g x)
  irreducible : ∀ S : Submodule F A, Preserved σ S → S = ⊥ ∨ S = ⊤
  positive : Nontrivial A

theorem read_of_layer (Z : StableSeries π n) (i : Fin n) (h : Z.layer i σ)
    (hn : Nontrivial A) (hs : ∀ S : Submodule F A, Preserved σ S → S = ⊥ ∨ S = ⊤) :
    Nonempty (Read π (fun _ ↦ 1) (Z.step i.castSucc) (Z.step i.succ) σ) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (e.toLinearMap.comp (Z.lower i).mkQ)
  have eq (x : Z.step i.succ) : f x = e ((Z.lower i).mkQ x) :=
    LinearMap.congr_fun hf x
  refine ⟨⟨f,?_,?_,?_,hs,hn⟩⟩
  · intro a
    obtain ⟨x,rfl⟩ := (e.surjective.comp (Z.lower i).mkQ_surjective) a
    exact ⟨x,x.property,eq x⟩
  · intro x hx
    let z : Z.step i.succ := ⟨x,hx⟩
    change f z = 0 ↔ z ∈ Z.lower i
    rw [eq z,map_eq_zero_iff e e.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  intro g x hx
  let z : Z.step i.succ := ⟨x,hx⟩
  change σ g (f z) = (1 : F) • f ((Z.stable i.succ).subaction g z)
  rw [one_smul,eq,eq,he]
end

section

/-- Pull a flag back through a twist. The scalar does not affect stability. -/
def pull (T : StableSeries τ m) (f : V ≃ₗ[F] W) (c : G → Fˣ)
    (hf : ∀ g x, τ g (f x) = (c g).val • f (π g x)) : StableSeries π m where
  step i := (T.step i).comap f.toLinearMap
  stable i := by
    intro g x hx
    have h := T.stable i g (f x) hx
    rw [hf] at h
    exact (T.step i).smul_mem_iff (Units.ne_zero (c g)) |>.mp h
  increasing := fun _ _ hij ↦ Submodule.comap_mono (T.increasing hij)
  initial := by
    rw [T.initial,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr f.injective]
  final := by rw [T.final,Submodule.comap_top]

def read_pull (T : StableSeries τ m) (i : Fin m) (f : V ≃ₗ[F] W)
    (hf : ∀ g x, τ g (f x) = (c g).val • f (π g x))
    (L : Read τ (fun _ ↦ 1) (T.step i.castSucc) (T.step i.succ) ρ) :
    Read π c ((pull T f c hf).step i.castSucc) ((pull T f c hf).step i.succ) ρ where
  f := L.f.comp f.toLinearMap
  onto a := by
    obtain ⟨x,hx,h⟩ := L.onto a
    obtain ⟨y,rfl⟩ := f.surjective x
    exact ⟨y,hx,h⟩
  zero x hx := L.zero (f x) hx
  action g x hx := by
    change ρ g (L.f (f x)) = (c g).val • L.f (f (π g x))
    rw [L.action g (f x) hx,hf,Units.val_one,one_smul,map_smul]
  irreducible := L.irreducible
  positive := L.positive

theorem Read.reaches (L : Read π c l h σ) (hs : Preserved π h) {S : Submodule F V}
    (hS : Preserved π S) (ht : ¬ h ⊓ S ≤ l) :
    ∀ a, ∃ x ∈ h ⊓ S, L.f x = a := by
  have inv : Preserved σ ((h ⊓ S).map L.f) := by
    rintro g _ ⟨x,hx,rfl⟩
    rw [L.action g x hx.1]
    exact Submodule.smul_mem _ _ ⟨π g x,⟨hs g x hx.1,hS g x hx.2⟩,rfl⟩
  rcases L.irreducible _ inv with e|e
  · exfalso
    apply ht
    intro x hx
    apply (L.zero x hx.1).mp
    exact show L.f x ∈ (⊥ : Submodule F A) by rw [← e]; exact ⟨x,hx,rfl⟩
  intro a
  exact show a ∈ (h ⊓ S).map L.f by rw [e]; exact Submodule.mem_top
end

section

variable {Z : StableSeries π n} {Y : StableSeries π m} {i : Fin n} {j : Fin m}

/-- The first step of the second series with nonzero image on the
specified quotient of the first. -/
def Starts (Z : StableSeries π n) (i : Fin n) (Y : StableSeries π m) (j : Fin m) : Prop :=
  ¬ Z.step i.succ ⊓ Y.step j.succ ≤ Z.step i.castSucc ∧
    Z.step i.succ ⊓ Y.step j.castSucc ≤ Z.step i.castSucc

theorem exists_start (L : Read π c (Z.step i.castSucc) (Z.step i.succ) σ)
    (Y : StableSeries π m) : ∃ j, Starts Z i Y j := by
  classical
  let P (k : Fin (m+1)) := ¬ Z.step i.succ ⊓ Y.step k ≤ Z.step i.castSucc
  let d := Finset.univ.filter P
  haveI := L.positive
  have hd : d.Nonempty := by
    refine ⟨Fin.last m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    unfold P
    rw [Y.final,inf_top_eq]
    obtain ⟨a,ha⟩ := exists_ne (0 : A)
    obtain ⟨x,hx,rfl⟩ := L.onto a
    exact fun h ↦ ha ((L.zero x hx).mpr (h hx))
  have he := (Finset.mem_filter.mp (d.min'_mem hd)).2
  have hm : ∀ k, P k → d.min' hd ≤ k :=
    fun k hk ↦ Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  generalize d.min' hd = k at he hm
  induction k using Fin.cases with
  | zero =>
    exfalso
    apply he
    rw [Y.initial,inf_bot_eq]
    exact bot_le
  | succ k =>
    refine ⟨k,he,?_⟩
    by_contra h
    exact (not_le_of_gt (Fin.castSucc_lt_succ k)) (hm _ h)

theorem Starts.unique {j' : Fin m} (a : Starts Z i Y j) (b : Starts Z i Y j') : j = j' := by
  rcases lt_trichotomy j j' with h|h|h
  · exact False.elim (a.1 ((inf_le_inf_left _ (Y.increasing (show j.succ ≤ j'.castSucc from h))).trans b.2))
  · exact h
  · exact False.elim (b.1 ((inf_le_inf_left _ (Y.increasing (show j'.succ ≤ j.castSucc from h))).trans a.2))

theorem Starts.symm (s : Starts Z i Y j)
    (R : Read π c (Y.step j.castSucc) (Y.step j.succ) ρ) : Starts Y j Z i := by
  obtain ⟨x,hx,h⟩ := SetLike.not_le_iff_exists.mp s.1
  have hx' : x ∉ Y.step j.castSucc := fun he ↦ h (s.2 ⟨hx.1,he⟩)
  refine ⟨fun q ↦ hx' (q ⟨hx.2,hx.1⟩),?_⟩
  by_contra he
  obtain ⟨y,hy,ey⟩ := R.reaches (Y.stable _) (Z.stable _) he (R.f x)
  have hq : x - y ∈ Y.step j.castSucc := by
    apply (R.zero _ ((Y.step _).sub_mem hx.2 hy.1)).mp
    rw [map_sub,ey,sub_self]
  have hy' : y ∈ Z.step i.succ :=
    Z.increasing (Fin.castSucc_lt_succ i).le hy.2
  have hd := s.2 (show x-y ∈ Z.step i.succ ⊓ Y.step j.castSucc from
    ⟨(Z.step _).sub_mem hx.1 hy',hq⟩)
  exact h (by simpa using (Z.step _).add_mem hd hy.2)
end

section

variable {Z : StableSeries π n} {Y : StableSeries π m} {i : Fin n} {j : Fin m}

/-- The common refinement gives the intertwiner on the two quotients.
The character is retained, even when the simple factors have multiplicity. -/
theorem Starts.twist (s : Starts Z i Y j)
    (L : Read π (fun _ ↦ 1) (Z.step i.castSucc) (Z.step i.succ) σ)
    (R : Read π c (Y.step j.castSucc) (Y.step j.succ) ρ) :
    ∃ f : A ≃ₗ[F] B, ∀ g x, ρ g (f x) = (c g).val • f (σ g x) := by
  have u := s.symm R
  let H := Z.step i.succ ⊓ Y.step j.succ
  let p := L.f.comp H.subtype
  let q := R.f.comp H.subtype
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨x,hx,e⟩ := L.reaches (Z.stable _) (Y.stable _) s.1 a
    exact ⟨⟨x,hx⟩,e⟩
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨x,hx,e⟩ := R.reaches (Y.stable _) (Z.stable _) u.1 b
    exact ⟨⟨x,⟨hx.2,hx.1⟩⟩,e⟩
  have eq (x : H) : p x = 0 ↔ q x = 0 := by
    change L.f x = 0 ↔ R.f x = 0
    rw [L.zero _ x.property.1,R.zero _ x.property.2]
    exact ⟨fun hx ↦ u.2 ⟨x.property.2,hx⟩,fun hx ↦ s.2 ⟨x.property.1,hx⟩⟩
  obtain ⟨w,hw⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let f := q.comp w
  have fp (x : H) : f (p x) = q x := by
    have h : p (w (p x) - x) = 0 := by
      rw [map_sub,← LinearMap.comp_apply,hw,LinearMap.id_apply,sub_self]
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans ((eq _).mp h))
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      obtain ⟨x,rfl⟩ := hp a
      obtain ⟨y,rfl⟩ := hp b
      rw [fp,fp] at h
      apply sub_eq_zero.mp
      rw [← map_sub,eq,map_sub,h,sub_self]
    intro b
    obtain ⟨x,rfl⟩ := hq b
    exact ⟨p x,fp x⟩
  refine ⟨LinearEquiv.ofBijective f bij,?_⟩
  intro g x
  obtain ⟨a,rfl⟩ := hp x
  let b : H := ⟨π g a,Z.stable _ _ _ a.property.1,Y.stable _ _ _ a.property.2⟩
  have hs : σ g (p a) = p b := by
    have t := L.action g a a.property.1
    rw [Units.val_one,one_smul] at t
    exact t
  change ρ g (f (p a)) = (c g).val • f (σ g (p a))
  rw [hs,fp,fp]
  exact R.action g a a.property.2
end

section

theorem matching (Z : StableSeries π n) (T : StableSeries τ m)
    (f : V ≃ₗ[F] W) (c : G → Fˣ) (hf : ∀ g x, τ g (f x) = (c g).val • f (π g x))
    {A : Fin n → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]
    {B : Fin m → Type u} [∀ j, AddCommGroup (B j)] [∀ j, Module F (B j)]
    (r : ∀ i, G →* Module.End F (A i)) (s : ∀ j, G →* Module.End F (B j))
    (hr : ∀ i, Z.layer i (r i)) (hs : ∀ j, T.layer j (s j))
    (ar : ∀ i, Nontrivial (A i)) (as' : ∀ j, Nontrivial (B j))
    (br : ∀ i, ∀ S : Submodule F (A i), Preserved (r i) S → S = ⊥ ∨ S = ⊤)
    (bs : ∀ j, ∀ S : Submodule F (B j), Preserved (s j) S → S = ⊥ ∨ S = ⊤) :
    ∃ e : Fin n ≃ Fin m, ∀ i, ∃ t : A i ≃ₗ[F] B (e i),
      ∀ g x, s (e i) g (t x) = (c g).val • t (r i g x) := by
  let Y := pull T f c hf
  let left := fun i ↦ Classical.choice (read_of_layer Z i (hr i) (ar i) (br i))
  let right := fun j ↦ read_pull T j f hf (Classical.choice (read_of_layer T j (hs j) (as' j) (bs j)))
  choose e he using fun i ↦ exists_start (left i) Y
  choose d hd using fun j ↦ exists_start (right j) Z
  let eq : Fin n ≃ Fin m :=
    ⟨e,d,fun i ↦ (hd (e i)).unique ((he i).symm (right _)),
      fun j ↦ (he (d j)).unique ((hd j).symm (left _))⟩
  exact ⟨eq,fun i ↦ (he i).twist (left i) (right _)⟩
end

end BUFM.TwistedSeries
end


noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil AtCoefficient
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
namespace FullComponents
open LocalWD Jacquet.Support Jacquet
namespace LocalFactors
namespace LocalSupport
open LocalSpace LinearLabels LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
namespace InducedTwist
open LocalWD.Infinity
open scoped Classical
variable {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {T : Bijections R₂} {J : LocalTheorems.{u}} {M₀ : Models.{u}}
    {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀] {d₀ : A₀ → ℕ}

section

def detChar (C : ClassChar N) (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    GL ι (panel b).F →* (ULift.{u} ℂ)ˣ :=
  (onLocalUnits C.fin b).comp GeneralLinearGroup.det

theorem detOpen (C : ClassChar N) (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    IsOpen ((detChar C b ι).ker : Set (GL ι (panel b).F)) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  have hc : Continuous (GeneralLinearGroup.det : GL ι (panel b).F → (panel b).Fˣ) := by
    apply Units.continuous_iff.mpr
    have hd : Continuous (fun g : GL ι (panel b).F ↦ g.val.det) :=
      Units.continuous_val.matrix_det
    refine ⟨hd,?_⟩
    simp only [← map_inv]
    exact hd.comp continuous_inv
  have ht := ScalarInertia.smooth_product (b:=b) C 1 (fun _ _ _ ↦ rfl)
  rw [mul_one] at ht
  have h := (ht.comp_continuous hc).isOpen_fiber 1
  have he : ((detChar C b ι).ker : Set (GL ι (panel b).F)) =
      {g : GL ι (panel b).F | (detChar C b ι g).val = 1} := by
    ext g
    simp only [SetLike.mem_coe,MonoidHom.mem_ker,Set.mem_setOf_eq,Units.val_eq_one]
  rw [he]
  exact h
end

section
def characterAction (V : LocalSpace (panel b) ι) (a : ClassChar N) :
    GL ι (panel b).F →* Module.End (ULift.{u} ℂ) V.space where
  toFun g := (detChar a b ι g).val • V.r g
  map_one' := by rw [map_one,Units.val_one,one_smul,map_one]
  map_mul' g h := by
    rw [map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

def changed (V : LocalSpace (panel b) ι) (a : ClassChar N) : LocalSpace (panel b) ι :=
  ⟨V.space,characterAction V a⟩

theorem changed_apply (V : LocalSpace (panel b) ι) (a : ClassChar N) (g : GL ι (panel b).F) (x : V.space) :
    (changed V a).r g x = (detChar a b ι g).val • V.r g x := rfl

theorem changed_simple {V : LocalSpace (panel b) ι} (hv : V.simple) (a : ClassChar N) : (changed V a).simple := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  refine ⟨hv.nonzero,?_,?_⟩
  · intro x
    obtain ⟨U,hU⟩ := hv.smooth x
    let N : OpenSubgroup (GL ι (panel b).F) :=
      ⟨(detChar a b ι).ker,detOpen a b ι⟩
    refine ⟨U ⊓ N,?_⟩
    intro g hg
    change (detChar a b ι g).val • V.r g x = x
    rw [show detChar a b ι g = 1 from hg.2,Units.val_one,one_smul,hU g hg.1]
  · intro A hA
    apply hv.simple
    intro g y hy
    have he := A.smul_mem ((detChar a b ι g)⁻¹).val (hA g y hy)
    change ((detChar a b ι g)⁻¹).val • (detChar a b ι g).val • V.r g y ∈ A at he
    rwa [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at he
end

section

theorem repack {r : ℕ} (e : n = r)
    (D : Parameter (reference b) r) (hD : D.FrobeniusSemisimple) :
    ∃ B : Parameter (reference b) n, B.FrobeniusSemisimple ∧
      cardChange e B.label = D.label ∧ parameterCode B = parameterCode D := by
  subst r
  exact ⟨D,hD,rfl,rfl⟩

theorem has_twist (T : Bijections R₂) (J : LocalTheorems.{u}) (C : ClassChar N)
    (A : Parameter (reference b) n) (hn : 0 < n) :
    ∃ B : Parameter (reference b) n, B.FrobeniusSemisimple ∧
      smoothTwist C.fin (onFin (T.inverse.all J).models A) (onFin (T.inverse.all J).models B) := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  let M := (T.inverse.all J).models
  let X := onFin M A
  have hx : X.simple := M.simple _ _
  let Y := changed X C
  have hy : Y.simple := changed_simple hx C
  let D := (T.atPlace b).param Y hy
  have hd : D.FrobeniusSemisimple := (T.atPlace b).normal Y hy
  obtain ⟨B,hB,he,_⟩ := repack (n:=n) (by simp) D hd
  obtain ⟨f,hf⟩ := inverse_at_forward T J Y hy (finLabel B) he.symm
  refine ⟨B,hB,f.symm,?_⟩
  intro g x
  apply f.injective
  let c : ULift.{u} ℂ := (detChar C b (ULift.{u} (Fin n)) g).val
  exact (hf g (f.symm x)).trans <| (congrArg (Y.r g) (f.apply_symm_apply x)).trans <|
    ((map_smul f c (f.symm (X.r g x))).trans
      (congrArg (fun v : Y.space ↦ c • v) (f.apply_symm_apply (X.r g x)))).symm

theorem code_rank {m : ℕ} {A : Parameter (reference b) n} {B : Parameter (reference b) m}
    (h : parameterCode A = parameterCode B) : n = m := by
  obtain ⟨e,_⟩ := equal.mp h
  simpa [VectorAt] using e.finrank_eq.symm

theorem linked_twists {X Y Z : LocalSpace (panel b) ι}
    (hy : smoothTwist χ₀ X Y) (hz : smoothTwist χ₀ X Z) : linkedSpaces (v:=b) Y Z := by
  obtain ⟨f,hf⟩ := hy
  obtain ⟨g,hg⟩ := hz
  refine ⟨f.symm.trans g,?_⟩
  intro a y
  obtain ⟨x,rfl⟩ := f.surjective y
  simp only [LinearEquiv.trans_apply,hf,hg,map_smul,f.symm_apply_apply]
end

section

theorem forward_repack {r : ℕ} (e : n = r)
    (D : Parameter (reference b) n) (hD : D.FrobeniusSemisimple) :
    ∃ B : Parameter (reference b) r, B.FrobeniusSemisimple ∧
      cardChange e D.label = B.label ∧ parameterCode D = parameterCode B := by
  subst r
  exact ⟨D,hD,rfl,rfl⟩

theorem linked_fin (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T) (hn : 0 < n)
    {A B : Parameter (reference b) n} (ha : A.FrobeniusSemisimple) (hb : B.FrobeniusSemisimple)
    (he : linkedSpaces (v:=b) (onFin (T.inverse.all J).models A) (onFin (T.inverse.all J).models B)) :
    parameterCode A = parameterCode B := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  obtain ⟨A',ha',hA,ca⟩ := forward_repack (r:=Fintype.card (ULift.{u} (Fin n))) (by simp) A ha
  obtain ⟨B',hb',hB,cb⟩ := forward_repack (r:=Fintype.card (ULift.{u} (Fin n))) (by simp) B hb
  unfold onFin finLabel at he
  rw [hA,hB] at he
  let M := (T.inverse.all J).models
  let X := M.space (ι:=ULift.{u} (Fin n)) b A'.label
  have hx : X.simple := M.simple _ _
  have first := linked_code T J ht X hx A' ha' ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩
  have second := linked_code T J ht X hx B' hb' he
  exact ca.trans (first.symm.trans (second.trans cb.symm))

def Carries (M : Models.{u}) (χ : Ideles N →* ℂˣ) (b : Place N) (x y : CodeAt b) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ A B : Parameter (reference b) n,
    A.FrobeniusSemisimple ∧ B.FrobeniusSemisimple ∧
    parameterCode A = x ∧ parameterCode B = y ∧ smoothTwist χ (onFin M A) (onFin M B)

theorem Carries.unique (T : Bijections R₂) (J : LocalTheorems.{u}) (ht : respectsIsomorphisms T)
    {x y z : CodeAt b} (a : Carries (T.inverse.all J).models χ₀ b x y)
    (d : Carries (T.inverse.all J).models χ₀ b x z) : y = z := by
  obtain ⟨n,hn,A,B,_,hb,rfl,rfl,h⟩ := a
  obtain ⟨m,_,A',B',_,hb',eq,rfl,h'⟩ := d
  have r := code_rank eq
  subst m
  unfold onFin finLabel at h'
  rw [label_of_parameterCode eq] at h'
  exact linked_fin T J ht hn hb hb' (linked_twists h h')
end

section

def Realizes (M : Models.{u}) (b : Place N) (χ : Ideles N →* ℂˣ)
    (f : CodeAt b → CodeAt b) : Prop :=
  ∀ x, genuine b x → Carries M χ b x (f x)

theorem getMap (T : Bijections R₂) (J : LocalTheorems.{u}) (C : ClassChar N)
    (b : Place N) :
    ∃ f : CodeAt b → CodeAt b, Realizes (T.inverse.all J).models b C.fin f := by
  have h : ∀ x, genuine b x → ∃ y, Carries (T.inverse.all J).models C.fin b x y := by
    rintro _ ⟨n,hn,A,hA,rfl⟩
    obtain ⟨B,hB,hh⟩ := has_twist T J C A hn
    exact ⟨_,n,hn,A,B,hA,hB,rfl,rfl,hh⟩
  exact ⟨fun x ↦ if a : genuine b x then (h x a).choose else 0,by
    intro x hx
    dsimp only
    rw [dif_pos hx]
    exact (h x hx).choose_spec⟩

variable {f : CodeAt b → CodeAt b}

theorem Realizes.valid (H : Realizes M₀ b χ₀ f) {x : CodeAt b} (hx : genuine b x) :
    genuine b (f x) := by
  obtain ⟨k,hk,_,B,_,hB,_,e,_⟩ := H x hx
  exact ⟨k,hk,B,hB,e⟩

theorem Realizes.model (H : Realizes M₀ b χ₀ f) (hn : 0 < n)
    (A : Parameter (reference b) n) (ha : A.FrobeniusSemisimple) :
    ∃ B : Parameter (reference b) n, B.FrobeniusSemisimple ∧
      smoothTwist χ₀ (onFin M₀ A) (onFin M₀ B) ∧ f (parameterCode A) = parameterCode B := by
  obtain ⟨m,_,A',B,_,hB,e,t,w⟩ := H _ ⟨n,hn,A,ha,rfl⟩
  have r := code_rank e
  subst m
  unfold onFin finLabel at w
  rw [label_of_parameterCode e] at w
  exact ⟨B,hB,w,t.symm⟩

theorem Realizes.discrete (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (H : Realizes (T.inverse.all J).models b χ₀ f)
    (h : discreteCharacter (T.inverse.all J).models R₂ b χ₀) :
    ∀ x, genuine b x → indecomposable x →
      f x = Scaling.automorphism (operatorCharacter R₂ χ₀ b) x := by
  rintro _ ⟨k,hk,A,ha,rfl⟩ hd
  obtain ⟨B,hB,hh,e⟩ := h hk A ha hd
  exact Carries.unique T J ht (H _ ⟨k,hk,A,ha,rfl⟩) ⟨k,hk,A,B,ha,hB,rfl,e,hh⟩
end

section

variable {f : CodeAt b → CodeAt b}

theorem Realizes.any_rank (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (H : Realizes (T.inverse.all J).models b χ₀ f)
    [Nonempty ι] (X Y : LocalSpace (panel b) ι) (hx : X.simple) (hy : Y.simple)
    (tw : smoothTwist χ₀ X Y) :
    f (parameterCode ((T.atPlace b).param X hx)) = parameterCode ((T.atPlace b).param Y hy) := by
  let M := (T.inverse.all J).models
  let A := (T.atPlace b).param X hx
  have ha : A.FrobeniusSemisimple := (T.atPlace b).normal X hx
  obtain ⟨B,hb,h,he⟩ := H.model Fintype.card_pos A ha
  let d : ULift.{u} Unit → ℕ := fun _ ↦ Fintype.card ι
  have hd : ∀ i, 0 < d i := fun _ ↦ Fintype.card_pos
  have eq : (∑ i, d i) = Fintype.card ι := by simp [d]
  obtain ⟨l,D,hD⟩ := commonParabolic.all_at_once (O:=O.ordered) O.layers hd eq
  letI := l
  have series (P : Parameter (reference b) (Fintype.card ι)) (hp : P.FrobeniusSemisimple) :
      hasSeries D M (fun _ ↦ P) {parameterCode P} := by
    have hP := hD (fun _ ↦ P) (fun _ ↦ hp)
    have e : (Finset.univ : Finset (ULift.{u} Unit)) = {ULift.up ()} := by
      ext x
      simp [Subsingleton.elim x (ULift.up ())]
    rw [e,Finset.singleton_val,Multiset.map_singleton,O.ordered.composition.singleton _
      ⟨_,Fintype.card_pos,P,hp,rfl⟩] at hP
    exact hP
  have hnew : smoothTwist χ₀ (M.space (ι:=ι) b A.label) Y := by
    obtain ⟨e,ef⟩ := inverse_at_forward T J X hx A.label rfl
    obtain ⟨w,hw⟩ := tw
    refine ⟨e.trans w,fun g x ↦ ?_⟩
    have ew : e ((M.space (ι:=ι) b A.label).r g x) = X.r g (e x) := ef g x
    exact (hw g (e x)).trans (congrArg
      (fun v : X.space ↦ (onLocalUnits χ₀ b (GeneralLinearGroup.det g)).val • w v) ew.symm)
  obtain ⟨D',hD',e',hl⟩ := (series A ha).unique_twisted_member (series B hb)
    (Multiset.mem_singleton_self _) hy hnew hd (fun _ ↦ h)
  exact he.trans ((linked_code T J ht Y hy D' hD' hl).trans e').symm
end

section

variable {f : CodeAt b → CodeAt b}

theorem Realizes.on_models (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (H : Realizes (T.inverse.all J).models b χ₀ f)
    [Nonempty ι] {A B : Parameter (reference b) (Fintype.card ι)}
    (ha : A.FrobeniusSemisimple) (hb : B.FrobeniusSemisimple)
    (tw : smoothTwist χ₀ ((T.inverse.all J).models.space (ι:=ι) b A.label)
        ((T.inverse.all J).models.space (ι:=ι) b B.label)) :
    f (parameterCode A) = parameterCode B := by
  let M := (T.inverse.all J).models
  let X := M.space (ι:=ι) b A.label
  let Y := M.space (ι:=ι) b B.label
  have hx : X.simple := M.simple _ _
  have hy : Y.simple := M.simple _ _
  have first := linked_code T J ht X hx A ha ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩
  have second := linked_code T J ht Y hy B hb ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩
  rw [← first,← second]
  exact H.any_rank T J ht O X Y hx hy tw

theorem image_under_matching {k m : ℕ} {X : Type*} (f : X → X) (a : Fin k → X) (b : Fin m → X)
    (e : Fin k ≃ Fin m) (h : ∀ i, f (a i) = b (e i)) :
    (Finset.univ.val.map a).map f = Finset.univ.val.map b := by
  have he : (Finset.univ.map e.toEmbedding).val = Finset.univ.val := by
    apply congrArg Finset.val
    ext i
    exact ⟨fun _ ↦ Finset.mem_univ _,fun _ ↦ Finset.mem_map.mpr
      ⟨e.symm i,Finset.mem_univ _,e.apply_symm_apply i⟩⟩
  have eq : f ∘ a = b ∘ e.toEmbedding := funext h
  rw [Multiset.map_map,eq,← Multiset.map_map]
  exact congrArg (Multiset.map b) he
end

section

variable {f : CodeAt b → CodeAt b}

theorem Realizes.induced (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (χ : ClassChar N) (H : Realizes (T.inverse.all J).models b χ.fin f)
    [LinearOrder A₀] [Nonempty ι] (D : Blocks ι (blockAt d₀))
    (hd : ∀ i, 0 < d₀ i)
    (C E : ∀ i, Parameter (reference b) (d₀ i))
    (hc : ∀ i, smoothTwist χ.fin (onFin (T.inverse.all J).models (C i))
      (onFin (T.inverse.all J).models (E i)))
    {s t : FactorsAt b}
    (a : hasSeries D (T.inverse.all J).models C s)
    (z : hasSeries D (T.inverse.all J).models E t) : s.map f = t := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  let M := (T.inverse.all J).models
  have prod :
      ∃ e : smoothVectors (productAction M 0 C D) ≃ₗ[ULift.{u} ℂ]
        smoothVectors (productAction M 0 E D), ∀ g x,
          translate (productAction M 0 E D) g (e x) =
            (detChar χ b ι g).val • e (translate (productAction M 0 C D) g x) := by
    letI : ∀ i, Nonempty (blockAt d₀ i) := fun i ↦ ⟨⟨⟨0,hd i⟩⟩⟩
    unfold smoothTwist at hc
    choose e he using hc
    exact D.induction_by_character (P:=panel b) (C:=fun i ↦ (onFin M (C i)).compact)
      (T:=fun i ↦ (onFin M (E i)).compact) (CuspidalBlocks.normScale b) (onLocalUnits χ.fin b) (detOpen χ b ι)
      (fun i ↦ (onFin M (C i)).r) (fun i ↦ (onFin M (E i)).r) e he
      (D.normalize (panel b) (panelVal b) 0)
  obtain ⟨u,hu⟩ := prod
  obtain ⟨k,U,Z,hU,hZ,rfl⟩ := a
  obtain ⟨m,V,Y,hV,hY,rfl⟩ := z
  let X i := M.space (ι:=ι) b (U i).label
  let W j := M.space (ι:=ι) b (V j).label
  have sx (i) : (X i).simple := M.simple _ _
  have sy (j) : (W j).simple := M.simple _ _
  obtain ⟨r,hr⟩ := BUFM.TwistedSeries.matching Z Y u (detChar χ b ι) hu
    (A:=fun i ↦ (X i).space) (B:=fun j ↦ (W j).space)
    (fun i ↦ (X i).r) (fun j ↦ (W j).r) hZ hY
    (fun i ↦ (sx i).nonzero) (fun j ↦ (sy j).nonzero)
    (fun i ↦ (sx i).simple) (fun j ↦ (sy j).simple)
  exact image_under_matching f _ _ r (fun i ↦ H.on_models T J ht O (hU i) (hV (r i)) (hr i))
end

section

variable {f : CodeAt b → CodeAt b}

theorem Realizes.onLists (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (χ : ClassChar N) (H : Realizes (T.inverse.all J).models b χ.fin f)
    [Nonempty A₀] (d : A₀ → ℕ) (hd : ∀ i, 0 < d i)
    (C : ∀ i, Parameter (reference b) (d i)) (hC : ∀ i, (C i).FrobeniusSemisimple) :
    let x := Finset.univ.val.map (fun i ↦ parameterCode (C i))
    (O.ordered.composition.J x).map f = O.ordered.composition.J (x.map f) := by
  choose E hE he eq using fun i ↦ H.model (hd i) (C i) (hC i)
  let k := ∑ i, d i
  have hk : 0 < k := Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty
  letI : Nonempty (ULift.{u} (Fin k)) := ⟨⟨⟨0,hk⟩⟩⟩
  have hcard : k = Fintype.card (ULift.{u} (Fin k)) := by simp
  obtain ⟨l,D,hD⟩ := commonParabolic.all_at_once (O:=O.ordered) O.layers hd hcard
  letI := l
  have key := H.induced T J ht O χ D hd C E he (hD C hC) (hD E hE)
  have hmap : f ∘ (fun i ↦ parameterCode (C i)) = fun i ↦ parameterCode (E i) := funext eq
  dsimp only
  rw [Multiset.map_map,hmap]
  exact key

theorem Realizes.pair (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (χ : ClassChar N) (H : Realizes (T.inverse.all J).models b χ.fin f)
    {x y : CodeAt b} (hx : genuine b x) (hy : genuine b y) :
    (O.H.row [x,y]).map f = O.H.row [f x,f y] := by
  have order {x y : CodeAt b} (h : genuine b x) (k : genuine b y) :
      O.H.row [x,y] = O.ordered.composition.J ([x,y] : FactorsAt b) := by
    apply O.H.sorted_value (genuine_positive b) (by simp)
    simpa using And.intro h k
  rw [order hx hy,order (H.valid hx) (H.valid hy)]
  obtain ⟨n,hn,A,hA,rfl⟩ := hx
  obtain ⟨m,hm,B,hB,rfl⟩ := hy
  let p : ULift.{u} Bool → Σ r : ℕ, Parameter (reference b) r :=
    fun i ↦ if i.down then ⟨m,B⟩ else ⟨n,A⟩
  have hd (i) : 0 < (p i).1 := by
    rcases i with ⟨_ | _⟩
    · exact hn
    · exact hm
  have hC (i) : (p i).2.FrobeniusSemisimple := by
    rcases i with ⟨_ | _⟩
    · exact hA
    · exact hB
  have key := H.onLists T J ht O χ _ hd _ hC
  have hh : (Finset.univ : Finset (ULift.{u} Bool)) = {ULift.up false,ULift.up true} := by
    ext i
    rcases i with ⟨_ | _⟩ <;> simp
  dsimp only at key
  rw [hh] at key
  simpa [p] using key
end

section

/-- The same determinant action accounts for every irreducible in the
induced products, including those without a Whittaker model. -/
theorem all_twists (T : Bijections R₂) (J : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (O : FixedParabolicClassification (T.inverse.all J).models b)
    (χ : ClassChar N) (h : discreteCharacter (T.inverse.all J).models R₂ b χ.fin) :
    Nonempty (DiscreteTwists T O.ordered χ.fin) := by
  obtain ⟨f,H⟩ := getMap T J χ b
  let twist : PairMap O.ordered.H :=
    ⟨f,fun hx ↦ H.valid hx,fun hx hy ↦ H.pair T J ht O χ hx hy⟩
  refine ⟨⟨twist,H.discrete T J ht h,?_⟩⟩
  intro ι _ _ _ X Y hX hY htw
  exact H.any_rank T J ht O X Y hX hY htw
end

end InducedTwist
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})



section

theorem CuspidalData.withFixedParabolics.discrete {W : CuspidalData.{u}}
    (h : W.withFixedParabolics) : W.withDiscreteTwists := by
  obtain ⟨hN,hW,B,hJ,hC⟩ := h
  refine ⟨hN,hW,B,?_,hC⟩
  intro K _ _ v
  obtain ⟨O,hO⟩ := hJ v
  exact ⟨O.ordered,fun χ ↦ InducedTwist.all_twists W.correspondence
    (W.inductionFromParameters B) (degreeOneLaw.isomorphic hW.naturality) O χ (hO χ)⟩
end
end Published
end BUFM.PositiveBG
end

