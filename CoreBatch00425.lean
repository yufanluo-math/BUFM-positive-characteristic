import CoreBatch00113
import CoreBatch00280
import CoreBatch00236
import CoreBatch00256
import CoreBatch00195
import CoreBatch00299
import Mathlib.LinearAlgebra.Semisimple
import CoreBatch00391
import CoreBatch00248


-- Positive.FixedLinesAndKernelsOfSimpleQuotients
section



/-! # The kernel of a quotient through a single compact fixed line -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
open scoped Classical
namespace SphericalLine
variable {F G V W Z : Type u} [Field F] [CharZero F] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F Z}
  {H : Subgroup G} {U D : Submodule F V}

def simple (r : G →* Module.End F V) : Prop :=
  ∀ U : Submodule F V, Preserved r U → U = ⊥ ∨ U = ⊤

def oneLine (r : G →* Module.End F V) (H : Subgroup G) : Prop :=
  ∀ x ∈ FixSpace (r.comp H.subtype), x ≠ 0 →
    ∀ y ∈ FixSpace (r.comp H.subtype), ∃ c : F, c • x = y

def hom (r : G →* Module.End F V) (s : G →* Module.End F W) (f : V →ₗ[F] W) :=
  ∀ g v, f (r g v) = s g (f v)

omit [CharZero F] in
theorem hom.onto {f : V →ₗ[F] W} (h : hom r s f) (hs : simple s)
    {x : V} (hx : f x ≠ 0) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply (hs (LinearMap.range f) ?_).resolve_left
  · exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨x,rfl⟩,hx⟩
  · rintro g _ ⟨v,rfl⟩
    exact ⟨r g v,h g v⟩

omit [CharZero F] in
theorem hom.kernel {f : V →ₗ[F] W} (h : hom r s f) : Preserved r (ker f) := by
  intro g x hx
  rw [mem_ker,h,show f x = 0 from hx,map_zero]

omit [CharZero F] in
theorem smooth_on (h : Preserved r U) (hs : Smooth (r.comp H.subtype)) :
    Smooth (h.subaction.comp H.subtype) :=
  smooth_sub hs U.subtype U.subtype_injective (fun _ _ ↦ rfl)

theorem lift {f : V →ₗ[F] W} (h : hom r s f) (hs : Smooth (r.comp H.subtype))
    (hf : Function.Surjective f) (hn : FixSpace (s.comp H.subtype) ≠ ⊥) :
    ∃ x ∈ FixSpace (r.comp H.subtype), f x ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨x,hx,he⟩ := Parabolic.lift_fixed hs (s:=s.comp H.subtype) f hf
    (fun g ↦ h g.val) y hy
  exact ⟨x,he,hx.symm ▸ hn⟩

end SphericalLine
end BUFM.Jacquet

end
end


-- Positive.ComparisonOfTwoSimpleQuotientsWithFixedVectors
section


/-! # Comparison of kernels of spherical quotients -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
open scoped Classical
namespace SphericalLine
variable {F G V W Z : Type u} [Field F] [CharZero F] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F Z}
  {H : Subgroup G} {U D : Submodule F V}

theorem kernel_le (hs : Smooth (r.comp H.subtype)) (hl : oneLine r H)
    {f : V →ₗ[F] W} {g : V →ₗ[F] Z} (hf : hom r s f) (hg : hom r a g) (ha : simple a)
    {x : V} (hv : x ∈ FixSpace (r.comp H.subtype)) (hx : f x ≠ 0)
    (hn : FixSpace (a.comp H.subtype) ≠ ⊥) : ker f ≤ ker g := by
  intro y hy
  by_contra hne
  let k := g.comp (ker f).subtype
  have hk : hom hf.kernel.subaction a k := fun b z ↦ hg b z.val
  obtain ⟨z,hz,hkz⟩ := lift hk (smooth_on hf.kernel hs)
    (hk.onto ha (x:=⟨y,hy⟩) hne) hn
  obtain ⟨c,hc⟩ := hl x hv (fun e ↦ hx (e ▸ f.map_zero)) z.val
    (fun b ↦ congrArg Subtype.val (hz b))
  have he : c • f x = 0 := by rw [← map_smul,hc]; exact z.prop
  have hc₀ := (smul_eq_zero.mp he).resolve_right hx
  apply hkz
  change g z.val = 0
  rw [← hc,hc₀,zero_smul,map_zero]

omit [CharZero F] in
theorem descend {f : V →ₗ[F] W} {g : V →ₗ[F] Z}
    (hf : hom r s f) (hg : hom r a g) (h₁ : Function.Surjective f) (h₂ : Function.Surjective g)
    (h : ker f = ker g) : ∃ e : W ≃ₗ[F] Z, hom s a e.toLinearMap := by
  obtain ⟨j,hj⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr h₁)
  let l := g.comp j
  have key (x : V) : l (f x) = g x := by
    apply sub_eq_zero.mp
    change g (j (f x)) - g x = 0
    rw [← map_sub,← mem_ker,← h,mem_ker,map_sub,← comp_apply,hj,id_apply,sub_self]
  have hi : Function.Injective l := by
    rintro w w' he
    obtain ⟨x,rfl⟩ := h₁ w
    obtain ⟨y,rfl⟩ := h₁ w'
    rw [key,key] at he
    rw [← sub_eq_zero,← map_sub,← mem_ker,h,mem_ker,map_sub,sub_eq_zero,he]
  have ho : Function.Surjective l := fun z ↦ by
    obtain ⟨x,rfl⟩ := h₂ z
    exact ⟨_,key x⟩
  refine ⟨LinearEquiv.ofBijective l ⟨hi,ho⟩,?_⟩
  intro b x
  obtain ⟨y,rfl⟩ := h₁ x
  change l (s b (f y)) = a b (l (f y))
  rw [← hf b,key,key,hg b]

end SphericalLine
end BUFM.Jacquet

end
end


-- Positive.TheFixedLineInEachSphericalSubquotient
section


/-! # The fixed line belongs to every submodule with a spherical quotient -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
open scoped Classical
namespace SphericalLine
variable {F G V W Z : Type u} [Field F] [CharZero F] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F Z}
  {H : Subgroup G} {U D : Submodule F V}

omit [CharZero F] in
theorem oneLine.sub (hl : oneLine r H) (hu : Preserved r U) : oneLine hu.subaction H := by
  intro x hx hn y hy
  obtain ⟨c,hc⟩ := hl x.val (fun g ↦ congrArg Subtype.val (hx g))
    (fun e ↦ hn (Subtype.ext e)) y.val (fun g ↦ congrArg Subtype.val (hy g))
  exact ⟨c,Subtype.ext hc⟩

theorem through (hs : Smooth (r.comp H.subtype)) (hl : oneLine r H)
    (hu : Preserved r U) (f : U →ₗ[F] W) (hf : hom hu.subaction s f)
    (ho : Function.Surjective f) (hn : FixSpace (s.comp H.subtype) ≠ ⊥)
    {x : V} (hx : x ∈ FixSpace (r.comp H.subtype)) (hx₀ : x ≠ 0) :
    ∃ e : x ∈ U, f ⟨x,e⟩ ≠ 0 := by
  obtain ⟨y,hy,hy₀⟩ := lift hf (smooth_on hu hs) ho hn
  obtain ⟨c,rfl⟩ := hl y.val (fun b ↦ congrArg Subtype.val (hy b))
    (fun e ↦ hy₀ ((Subtype.ext e : y = 0) ▸ f.map_zero)) x hx
  have hc : c ≠ 0 := fun e ↦ hx₀ (by rw [e,zero_smul])
  refine ⟨U.smul_mem c y.prop,?_⟩
  change f (c • y) ≠ 0
  rw [map_smul]
  exact smul_ne_zero hc hy₀

omit [CharZero F] in
theorem restrict_hom (hU : Preserved r U) (hD : Preserved r D) (i : D ≤ U)
    (f : U →ₗ[F] W) (hf : hom hU.subaction s f) :
    hom hD.subaction s (f.comp (Submodule.inclusion i)) :=
  fun g x ↦ hf g (Submodule.inclusion i x)

end SphericalLine
end BUFM.Jacquet

end
end


-- Positive.UniquenessOfASphericalSubquotientWithOneFixedLine
section


/-! # Uniqueness of the spherical irreducible subquotient from one compact fixed line -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
open scoped Classical
namespace SphericalLine
variable {F G V W Z : Type u} [Field F] [CharZero F] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F Z}
  {H : Subgroup G} {U D : Submodule F V}

theorem unique (hs : Smooth (r.comp H.subtype)) (hl : oneLine r H)
    (h₁ : simple s) (h₂ : simple a)
    (u : FixSpace (s.comp H.subtype) ≠ ⊥) (v : FixSpace (a.comp H.subtype) ≠ ⊥)
    (hu : Preserved r U) (hd : Preserved r D)
    (f : U →ₗ[F] W) (g : D →ₗ[F] Z) (hf : hom hu.subaction s f) (hg : hom hd.subaction a g)
    (fo : Function.Surjective f) (go : Function.Surjective g) :
    ∃ e : W ≃ₗ[F] Z, hom s a e.toLinearMap := by
  obtain ⟨x,hx,hfx⟩ := lift hf (smooth_on hu hs) fo u
  have he : x.val ∈ FixSpace (r.comp H.subtype) := fun b ↦ congrArg Subtype.val (hx b)
  have hn : x.val ≠ 0 := fun eq ↦ hfx ((Subtype.ext eq : x = 0) ▸ f.map_zero)
  obtain ⟨hxd,hgx⟩ := through hs hl hd g hg go v he hn
  have h : Preserved r (U ⊓ D) :=
    fun b y hy ↦ ⟨hu b y hy.1,hd b y hy.2⟩
  let z : ↥(U ⊓ D) := ⟨x.val,x.prop,hxd⟩
  have hz : z ∈ FixSpace (h.subaction.comp H.subtype) := fun b ↦ Subtype.ext (he b)
  have hf' := restrict_hom hu h inf_le_left f hf
  have hg' := restrict_hom hd h inf_le_right g hg
  have hfz : (f.comp (Submodule.inclusion (inf_le_left : U ⊓ D ≤ U))) z ≠ 0 := hfx
  have hgz : (g.comp (Submodule.inclusion (inf_le_right : U ⊓ D ≤ D))) z ≠ 0 := hgx
  exact descend hf' hg' (hf'.onto h₁ hfz) (hg'.onto h₂ hgz)
    (le_antisymm (kernel_le (smooth_on h hs) (hl.sub h) hf' hg' h₂ hz hfz v)
      (kernel_le (smooth_on h hs) (hl.sub h) hg' hf' h₁ hz hgz u))

end SphericalLine
end BUFM.Jacquet

end
end


-- Positive.TheFixedLineOfASmoothInducedCharacter
section




/-! # A fixed vector in a smooth induction from a character is determined at the identity -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
open scoped Classical
namespace SphericalLine
variable {F G V W Z : Type u} [Field F] [CharZero F] [Group G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
  {r : G →* Module.End F V} {s : G →* Module.End F W} {a : G →* Module.End F Z}
  {H : Subgroup G} {U D : Submodule F V}

open Series
variable [TopologicalSpace G] [IsTopologicalGroup G] {B : Subgroup G} {η : B →* F}

omit [CharZero F] in
theorem formula (b : B) (k : H) {x : induced η}
    (h : x ∈ FixSpace ((action η).comp H.subtype)) :
    x.val (b.val * k.val) = η b * x.val 1 := by
  have he : x.val (1 * k.val) = x.val 1 :=
    congrArg (fun f : induced η ↦ f.val 1) (h k)
  rw [one_mul] at he
  rw [x.prop.1,he]

omit [CharZero F] in
theorem single (η : B →* F) (h : FactorsThrough B H) : oneLine (action η) H := by
  intro x hx hn y hy
  have hv : x.val 1 ≠ 0 := by
    intro he
    apply hn
    refine Subtype.ext (funext fun g ↦ ?_)
    obtain ⟨b,k,rfl⟩ := h g
    change x.val _ = 0
    rw [formula b k hx,he,mul_zero]
  refine ⟨y.val 1 / x.val 1,Subtype.ext (funext fun g ↦ ?_)⟩
  obtain ⟨b,k,rfl⟩ := h g
  change _ * x.val (b.val * k.val) = y.val _
  rw [formula b k hx,formula b k hy,mul_left_comm,div_mul_cancel₀ _ hv]

end SphericalLine
end BUFM.Jacquet

end
end


-- Positive.TheSemisimpleOperatorOnACyclicSubgroup
section




/-! # Semisimplicity on the cyclic subgroup generated by one lift -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F G I : Type u} [Field F] [CharZero F] [Group G] [Group I]
    {n : ℕ} {ρ w : G →* Matrix (Fin n) (Fin n) F}
    {i : I →* G} {t : G} {C : GL (Fin n) F}

variable {L : Submodule F (Fin n → F)}

omit [CharZero F] in
theorem invariant_inverse (h : ∀ x ∈ L, ρ t *ᵥ x ∈ L) :
    ∀ x ∈ L, ρ t⁻¹ *ᵥ x ∈ L := by
  let f : L →ₗ[F] L := (toLin' (ρ t)).restrict (show ∀ x ∈ L, toLin' (ρ t) x ∈ L from h)
  have he (x : Fin n → F) : ρ t⁻¹ *ᵥ ρ t *ᵥ x = x := by
    rw [mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec]
  have hi : Function.Injective f := by
    intro a b hab
    have hval : ρ t *ᵥ a.val = ρ t *ᵥ b.val := congrArg Subtype.val hab
    exact Subtype.ext (by rw [← he a.val,hval,he])
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  have hh : ρ t *ᵥ y.val = x := congrArg Subtype.val hy
  rw [← hh,he]
  exact y.prop

omit [CharZero F] in
theorem invariant_iff :
    L ∈ Module.End.invtSubmodule (toLin' (ρ t)) ↔ StableSpace (ρ.comp (Subgroup.zpowers t).subtype) L := by
  let H : Subgroup G := {
    carrier := {g | ∀ x ∈ L, ρ g *ᵥ x ∈ L}
    one_mem' := by simp
    mul_mem' := by
      intro g k hg hk x hx
      rw [map_mul,← mulVec_mulVec]
      exact hg _ (hk x hx)
    inv_mem' := fun {g} hg ↦ invariant_inverse (t:=g) hg }
  constructor
  · intro h g
    exact (Subgroup.zpowers_le.mpr (show t ∈ H from fun x hx ↦ h hx)) g.prop
  intro h x hx
  exact h ⟨t,Subgroup.mem_zpowers t⟩ x hx

omit [CharZero F] in
theorem operator_iff : Module.End.IsSemisimple (toLin' (ρ t)) ↔
    CompletelyReducible (ρ.comp (Subgroup.zpowers t).subtype) := by
  rw [Module.End.isSemisimple_iff]
  constructor
  · intro h L hL
    obtain ⟨S,hS,hc⟩ := h L (invariant_iff.mpr hL)
    exact ⟨S,hc,invariant_iff.mp hS⟩
  intro h L hL
  obtain ⟨S,hc,hS⟩ := h L (invariant_iff.mp hL)
  exact ⟨S,invariant_iff.mpr hS,hc⟩

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.DirectSumsOfTheCorrectedActions
section



/-! # Direct sums and twists on Frobenius semisimplifications -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F G I : Type u} [Field F] [Group G] [Group I]
    {n : ℕ} {ρ w : G →* Matrix (Fin n) (Fin n) F}
    {i : I →* G} {t : G} {C : GL (Fin n) F}
variable {J : Type u} [Fintype J] [DecidableEq J] {d : J → ℕ}
    {r s : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) F}

omit [DecidableEq J] in
theorem block_nil {M : Blocks d F} (h : ∀ j, IsNilpotent (M j)) : IsNilpotent M := by
  choose k hk using h
  refine ⟨Finset.univ.sup k,funext fun j ↦ ?_⟩
  rw [Pi.pow_apply]
  exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ j)) (hk j)

theorem Related.sum (e : Fin n ≃ Index d) (h : ∀ j, Related i (r j) (s j)) :
    Related i (orthogonal e r) (orthogonal e s) := by
  constructor
  · intro x
    exact congrArg (sumMap F e) (funext fun j ↦ (h j).inertia x)
  · intro g
    have hc : Commute (fun j ↦ r j g) (fun j ↦ s j g) :=
      funext fun j ↦ (h j).commutes g
    exact hc.map (sumMap F e)
  intro g
  let M : Blocks d F := fun j ↦ r j g
  let N : Blocks d F := fun j ↦ s j g
  have hn : IsNilpotent (M-N) := block_nil (fun j ↦ (h j).nil g)
  obtain ⟨k,hk⟩ := hn
  have he : sumMap F e M - sumMap F e N = sumMap F e (M-N) := by
    change _ = (blockDiagonal' (M-N)).submatrix e e
    rw [blockDiagonal'_sub,submatrix_sub]
    rfl
  refine ⟨k,?_⟩
  change (sumMap F e M - sumMap F e N) ^ k = 0
  rw [he,← map_pow,hk]
  change (blockDiagonal' (0 : Blocks d F)).submatrix e e = 0
  rw [blockDiagonal'_zero]
  rfl

theorem Related.twist (h : Related i ρ w) (χ : G →* F) :
    Related i (tensor χ ρ) (tensor χ w) := by
  refine ⟨fun x ↦ congrArg ((χ (i x)) • ·) (h.inertia x),
    fun g ↦ ((h.commutes g).smul_left _).smul_right _,fun g ↦ ?_⟩
  change IsNilpotent (χ g • ρ g - χ g • w g)
  rw [← smul_sub]
  exact (h.nil g).smul _

theorem operator_sum (e : Fin n ≃ Index d) (h : ∀ j, Module.End.IsSemisimple (toLin' (r j t))) :
    Module.End.IsSemisimple (toLin' (orthogonal e r t)) := by
  rw [operator_iff]
  exact CompletelyReducible.orthogonal (fun j ↦ operator_iff.mp (h j)) e

theorem operator_twist (h : Module.End.IsSemisimple (toLin' (ρ t))) (χ : G →* F) :
    Module.End.IsSemisimple (toLin' (tensor χ ρ t)) := by
  rw [operator_iff]
  exact (operator_iff.mp h).twist (χ.toHomUnits.comp (Subgroup.zpowers t).subtype)

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.AUnipotentOperatorOfFiniteOrderInCharacteristicZero
section



/-! # Eliminating unipotent torsion by the geometric sum -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 490000
variable {F : Type u} [Field F] [CharZero F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m : ℕ}

include F in
theorem torsion_unipotent {B : Type v} [Ring B] [Algebra F B] {x : B}
    (hx : IsNilpotent (x-1)) (hm : m ≠ 0) (he : x^m = 1) : x = 1 := by
  obtain ⟨d,hd⟩ := hx
  apply sub_eq_zero.mp
  induction d with
  | zero =>
    rw [pow_zero] at hd
    exact (mul_one (x-1)).symm.trans (by rw [hd,mul_zero])
  | succ d ih =>
    cases d with
    | zero => rw [pow_one] at hd; exact hd
    | succ d =>
      apply ih
      let y := (x-1)^(d+1)
      have h : y*x = y := by
        rw [pow_succ (x-1) (d+1),mul_sub,mul_one,sub_eq_zero] at hd
        exact hd
      have ha (i : ℕ) : y*x^i = y := by
        induction i with
        | zero => rw [pow_zero,mul_one]
        | succ i hi => rw [pow_succ,← mul_assoc,hi,h]
      have hh : (m:F) • y = 0 := by
        calc
          _ = y * ∑ i ∈ Finset.range m, x^i := by
            rw [Finset.mul_sum]
            simp only [ha,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
          _ = 0 := by rw [show y = (x-1)^d * (x-1) from pow_succ _ _,mul_assoc,
                            mul_geom_sum,he,sub_self,mul_zero]
      exact (smul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hm)

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.DetectingSemisimplicityOnAPositivePower
section


/-! # Detecting semisimplicity on a positive power -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 490000
variable {F : Type u} [Field F] [CharZero F]
  {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m : ℕ}

theorem semisimple_root (A : (End F V)ˣ) (hm : m ≠ 0)
    (ha : (A.val^m).IsSemisimple) : A.val.IsSemisimple := by
  obtain ⟨S,_,hs⟩ := polynomial_part A.val
  have hp : S^m = A.val^m := (hs.power m).unique
    ⟨Commute.refl _, by rw [sub_self]; exact ⟨1,pow_one _⟩,ha⟩
  have hu := torsion_unipotent (F:=F) hs.unipotent hm (by
    rw [hs.commutes.units_inv_left.mul_pow,hp,← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val,inv_pow,Units.inv_mul])
  have he : S = A.val := by
    have h := congrArg (A.val * ·) hu
    beta_reduce at h
    rw [← mul_assoc,Units.mul_inv,one_mul,mul_one] at h
    exact h
  rw [← he]
  exact hs.semisimple

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.StandardBlockParabolic
section


/-! # Ordered matrix blocks, the parabolic and its diagonal projections -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

structure Blocks (ι : Type u) [LinearOrder ι] (D : I → Type u) where
  e : ι ≃ Σ i, D i
  sorted : Monotone fun a ↦ (e a).1

namespace Blocks
variable (d : Blocks ι D)

def tag (a : ι) : I := (d.e a).1

def row (i : I) : D i ↪ ι where
  toFun a := d.e.symm ⟨i,a⟩
  inj' := fun _ _ h ↦ by simpa using d.e.symm.injective h

omit [Fintype I] [Fintype ι] [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] in
@[simp] theorem tag_row (i : I) (a : D i) : d.tag (d.row i a) = i := by
  simp [tag,row]

def group (P : Panel.Place.{u}) : Subgroup (GL ι P.F) where
  carrier := {g | g.val.BlockTriangular d.tag}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun {_ _} hx hy ↦ Matrix.BlockTriangular.mul hx hy
  inv_mem' := by
    intro g hg
    letI := g.invertible
    change g.inv.BlockTriangular d.tag
    rw [← Matrix.inv_eq_left_inv g.inv_val]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

omit [Fintype I] [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] in
theorem upper (P : Panel.Place.{u}) : P.standardB ι ≤ d.group P := by
  intro g hg a b h
  exact hg (lt_of_not_ge fun hab ↦ (not_le.mpr h) (d.sorted hab))

variable (P)

def corner (i : I) : d.group P →* Matrix (D i) (D i) P.F where
  toFun g := g.val.val.submatrix (d.row i) (d.row i)
  map_one' := Matrix.submatrix_one_embedding _
  map_mul' g h := by
    ext a b
    change (g.val.val * h.val.val) (d.row i a) (d.row i b) = ((g.val.val.submatrix (d.row i) (d.row i)) *
      (h.val.val.submatrix (d.row i) (d.row i))) a b
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp d.e.symm,Fintype.sum_sigma,
      Fintype.sum_eq_single i]
    · rfl
    · intro j hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change g.val.val (d.row i a) (d.row j k) * h.val.val (d.row j k) (d.row i b) = 0
      rcases lt_or_gt_of_ne hj with hi|hi
      · exact mul_eq_zero_of_left (g.prop (by simp [hi])) _
      · exact mul_eq_zero_of_right _ (h.prop (by simp [hi]))

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.LeviProjectionsAndSections
section


/-! # The product of diagonal blocks is a section of the Levi quotient -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
variable (d : Blocks ι D) (P : Panel.Place.{u})

def project (i : I) : d.group P →* GL (D i) P.F := (d.corner P i).toHomUnits

def matrix : (∀ i, GL (D i) P.F) →* Matrix ι ι P.F where
  toFun x := (blockDiagonal' (fun i ↦ (x i).val)).submatrix d.e d.e
  map_one' := by
    change (blockDiagonal' (1 : ∀ i, Matrix (D i) (D i) P.F)).submatrix d.e d.e = 1
    rw [blockDiagonal'_one,submatrix_one_equiv]
  map_mul' x y := by
    rw [submatrix_mul_equiv,← blockDiagonal'_mul]
    rfl

theorem in_group (x : ∀ i, GL (D i) P.F) :
    (d.matrix P).toHomUnits x ∈ d.group P := by
  intro a b h
  change blockDiagonal' (fun i ↦ (x i).val) (d.e a) (d.e b) = 0
  rw [blockDiagonal'_apply]
  exact dif_neg (ne_of_gt h)

def put : (∀ i, GL (D i) P.F) →* d.group P :=
  (d.matrix P).toHomUnits.codRestrict _ (d.in_group P)

theorem project_put (x : ∀ i, GL (D i) P.F) (i : I) :
    d.project P i (d.put P x) = x i := by
  apply Units.ext
  ext a b
  change blockDiagonal' (fun j ↦ (x j).val) (d.e (d.e.symm ⟨i,a⟩)) (d.e (d.e.symm ⟨i,b⟩)) = _
  rw [d.e.apply_symm_apply,d.e.apply_symm_apply,blockDiagonal'_apply_eq]

def insert (i : I) : GL (D i) P.F →* d.group P :=
  (d.put P).comp (MonoidHom.mulSingle (fun j ↦ GL (D j) P.F) i)

theorem at_insert (i : I) (x : GL (D i) P.F) :
    d.project P i (d.insert P i x) = x :=
  (d.project_put P _ i).trans (Pi.mulSingle_eq_same (f:=fun j ↦ GL (D j) P.F) i x)

theorem off_insert (i j : I) (x : GL (D i) P.F) (h : j ≠ i) :
    d.project P j (d.insert P i x) = 1 :=
  (d.project_put P _ j).trans (Pi.mulSingle_eq_of_ne (f:=fun j ↦ GL (D j) P.F) h x)

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.IntegralLeviInclusions
section



/-! # Integral points of the Levi inclusion -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
variable (d : Blocks ι D) (P : Panel.Place.{u})

open Isobaric.Chamber

theorem put_integral (x : ∀ i, GL (D i) P.F) (hx : ∀ i, x i ∈ P.hyp (D i)) :
    integral P (d.put P x).val := by
  intro a b
  change blockDiagonal' (fun j ↦ (x j).val) (d.e a) (d.e b) ∈ P.O
  rw [blockDiagonal'_apply]
  split
  · exact Panel.Place.hyp_entry (hx _) _ _
  · exact P.O.zero_mem

theorem put_hyp (x : ∀ i, GL (D i) P.F) (hx : ∀ i, x i ∈ P.hyp (D i)) :
    (d.put P x).val ∈ P.hyp ι := by
  refine hyp_iff.mpr ⟨d.put_integral P x hx,?_⟩
  rw [← Subgroup.coe_inv,← map_inv]
  exact d.put_integral P x⁻¹ (fun i ↦ (P.hyp (D i)).inv_mem (hx i))

def compact (i : I) : P.hyp (D i) →* d.group P := (d.insert P i).comp (P.hyp _).subtype

theorem inside (i : I) (k : P.hyp (D i)) : (d.compact P i k).val ∈ P.hyp ι := by
  refine d.put_hyp P (Pi.mulSingle (f:=fun j ↦ GL (D j) P.F) i k.val) (fun j ↦ ?_)
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact k.prop
  rw [Pi.mulSingle_eq_of_ne h]
  exact (P.hyp _).one_mem

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ContinuousLeviInclusions
section


/-! # Continuity of the integral Levi embeddings -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
variable (d : Blocks ι D) (P : Panel.Place.{u})

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

omit [IsTopologicalRing P.F] in
theorem matrix_cont : Continuous (d.matrix P) := by
  apply continuous_matrix
  intro a b
  change Continuous (fun x : ∀ i, GL (D i) P.F ↦
    blockDiagonal' (fun j ↦ (x j).val) (d.e a) (d.e b))
  simp only [blockDiagonal'_apply]
  by_cases h : (d.e a).1 = (d.e b).1
  · simp only [dif_pos h]
    have hx : Continuous (fun x : ∀ i, GL (D i) P.F ↦ (x (d.e a).1).val) :=
      Units.continuous_val.comp (continuous_apply _)
    exact hx.matrix_elem _ _
  · simp only [dif_neg h]
    exact continuous_const

theorem put_cont : Continuous (d.put P) := by
  have h : Continuous (d.matrix P).toHomUnits := by
    refine Units.continuous_iff.mpr ⟨d.matrix_cont P,?_⟩
    simp only [← map_inv]
    exact (d.matrix_cont P).comp continuous_inv
  exact h.subtype_mk _

theorem insert_cont (i : I) : Continuous (d.insert P i) := by
  apply (d.put_cont P).comp
  refine continuous_pi fun j ↦ ?_
  change Continuous (fun x ↦ Pi.mulSingle (f:=fun l ↦ GL (D l) P.F) i x j)
  by_cases h : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
    exact continuous_id
  simp only [Pi.mulSingle_eq_of_ne h]
  exact continuous_const

theorem compact_cont (i : I) : Continuous (d.compact P i) :=
  (d.insert_cont P i).comp continuous_subtype_val

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TheSimultaneousKernelOfTheOrderedLeviProjections
section


/-! # The simultaneous kernel of the diagonal block projections inside the general linear group -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

variable (d : Blocks ι D)

def unipotentPart (P : Panel.Place.{u}) : Subgroup (GL ι P.F) :=
  (⨅ i, (d.project P i).ker).map (d.group P).subtype

theorem mem_unipotentPart (g : GL ι P.F) :
    g ∈ d.unipotentPart P ↔ ∃ h : g ∈ d.group P,
      ∀ i, d.project P i ⟨g,h⟩ = 1 := by
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    exact ⟨hx,Subgroup.mem_iInf.mp h⟩
  · rintro ⟨hg,h⟩
    exact ⟨⟨g,hg⟩,Subgroup.mem_iInf.mpr h,rfl⟩

theorem contained (P : Panel.Place.{u}) : d.unipotentPart P ≤ d.group P :=
  fun g hg ↦ ((d.mem_unipotentPart g).mp hg).choose

theorem identity_blocks (g : d.unipotentPart P) (i : I) :
    d.project P i ⟨g.val,d.contained P g.prop⟩ = 1 :=
  ((d.mem_unipotentPart g.val).mp g.prop).choose_spec i

omit [Fintype I] [Fintype ι] [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] in
theorem exists_row {a : ι} {i : I} (h : d.tag a = i) : ∃ x, d.row i x = a := by
  subst i
  exact ⟨(d.e a).2,d.e.symm_apply_apply a⟩

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ScalarMatricesProjectToTheSameScalarOnEveryLeviBlock
section


/-! # Projection of a scalar matrix to the diagonal blocks -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

def scalarElement (ι : Type u) [Fintype ι] [LinearOrder ι] (F : Type u) [Field F] :
    Fˣ →* GL ι F := Units.map (Matrix.scalar ι).toMonoidHom

variable (d : Blocks ι D)

omit [Fintype I] [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] in
theorem scalar_group (x : P.Fˣ) :
    scalarElement ι P.F x ∈ d.group P := by
  intro a b h
  have hn : a ≠ b := fun e ↦ h.ne (congrArg d.tag e.symm)
  change Matrix.scalar ι x.val a b = 0
  rw [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hn]

theorem scalar_project (x : P.Fˣ) (i : I) :
    d.project P i ⟨_,d.scalar_group x⟩ = scalarElement (D i) P.F x := by
  apply Units.ext
  ext a b
  change (Matrix.scalar ι x.val) (d.row i a) (d.row i b) =
    Matrix.scalar (D i) x.val a b
  by_cases h : a = b
  · simp [h,Matrix.scalar_apply]
  simp [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ h,
    Matrix.diagonal_apply_ne _ ((d.row i).injective.ne h)]

theorem scalar_det {F : Type u} [Field F] (x : Fˣ) :
    GeneralLinearGroup.det (scalarElement PUnit.{u+1} F x) = x := by
  apply Units.ext
  change (Matrix.scalar PUnit.{u+1} x.val).det = x.val
  rw [Matrix.det_unique,Matrix.scalar_apply,Matrix.diagonal_apply_eq]

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.DeterminantAsTheProductOfTheLeviDeterminants
section


/-! # Factorization of the determinant on a standard parabolic -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative

open scoped TensorProduct Multiplicative
variable (d : Blocks ι D)

def rowIso (i : I) : D i ≃ {a // d.tag a = i} :=
  Equiv.ofBijective (fun x ↦ ⟨d.row i x,d.tag_row i x⟩) (by
    constructor
    · exact fun _ _ h ↦ (d.row i).injective (congrArg Subtype.val h)
    · rintro ⟨a,h⟩
      obtain ⟨x,hx⟩ := d.exists_row h
      exact ⟨x,Subtype.ext hx⟩)

theorem square_det (g : d.group P) (i : I) :
    (GeneralLinearGroup.det (d.project P i g)).val =
      (g.val.val.toSquareBlock d.tag i).det :=
  Matrix.det_submatrix_equiv_self (d.rowIso i) (g.val.val.toSquareBlock d.tag i)

theorem det_formula [∀ i, Nonempty (D i)] (g : d.group P) :
    GeneralLinearGroup.det g.val = ∏ i, GeneralLinearGroup.det (d.project P i g) := by
  have he : Finset.univ.image d.tag = Finset.univ := by
    ext i
    obtain ⟨x⟩ := (inferInstance : Nonempty (D i))
    exact iff_of_true (Finset.mem_image.mpr ⟨d.row i x,Finset.mem_univ _,d.tag_row _ _⟩) (Finset.mem_univ i)
  have h : g.val.val.BlockTriangular d.tag := g.prop
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply,h.det,he]
  change _ = Units.coeHom P.F (∏ i, GeneralLinearGroup.det (d.project P i g))
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (d.square_det g i).symm

end Blocks
end BUFM.Jacquet.Parabolic

end
end
