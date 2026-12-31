import CoreBatch00693
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import CoreBatch00480
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.RingTheory.Filtration
import CoreBatch00682
import CoreBatch00719
import CoreBatch00699
import Mathlib.FieldTheory.Galois.Infinite
import CoreBatch00683


-- FirstBoundary
section



/-! # Contravariant connecting maps on the first variable of Ext

We need the connecting map at the third module, natural in a short
exact sequence. Its construction starts with an injective embedding of
the coefficient module. Higher degrees follow by dimension shifting.
-/
noncomputable section
namespace BUFM.SupportSequence
open CategoryTheory CategoryTheory.Limits
open scoped Classical ZeroObject
universe u
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4500

variable {R : Type u} [CommRing R]
local notation "M" => Mod R
variable {X X' Y Y' : Mod R} {S S' T : ShortComplex (Mod R)} {n : ℕ}

theorem graph {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P : A → B → Prop)
    (total : ∀ x, ∃ y, P x y)
    (add : ∀ {x y x' y'}, P x y → P x' y' → P (x + x') (y + y'))
    (scale : ∀ (a : R) {x y}, P x y → P (a • x) (a • y))
    (single : ∀ {y}, P 0 y → y = 0) :
    ∃ d : A →ₗ[R] B, ∀ x y, P x y ↔ d x = y := by
  choose d hd using total
  have unique {x y} (h : P x y) : d x = y := by
    apply sub_eq_zero.mp
    apply single
    simpa only [neg_one_smul,← sub_eq_add_neg,sub_self] using add (hd x) (scale (-1) h)
  refine ⟨⟨⟨d, fun x x' ↦ unique (add (hd x) (hd x'))⟩, fun a x ↦ unique (scale a (hd x))⟩,
      fun x y ↦ ⟨unique, ?_⟩⟩
  intro e
  rw [← e]
  exact hd x

structure Boundary (Y : M) (n : ℕ) where
  δ : ∀ (S : ShortComplex M), S.ShortExact → E S.X₁ Y n →ₗ[R] E S.X₃ Y (n+1)
  natural : ∀ {S S' : ShortComplex M} (hs : S.ShortExact) (hs' : S'.ShortExact) (a : S ⟶ S')
    (x : E S'.X₁ Y n), δ S hs (pull a.τ₁ Y n x) = pull a.τ₃ Y (n+1) (δ S' hs' x)
  lower : ∀ {S : ShortComplex M} (hs : S.ShortExact) (x : E S.X₂ Y n), δ S hs (pull S.f Y n x) = 0
  upper : ∀ {S : ShortComplex M} (hs : S.ShortExact), Function.Exact (δ S hs) (pull S.g Y (n+1))

def envelope (Y : M) : ShortComplex M :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π _) (cokernel.condition _)

theorem envelope_exact (Y : M) : (envelope Y).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel (Injective.ι Y))) (by dsimp [envelope]; infer_instance)
    (by dsimp [envelope]; infer_instance)

instance envelope_injective (Y : M) : Injective (envelope Y).X₂ :=
  Injective.injective_under Y

def square (ht : T.ShortExact) (S : ShortComplex M)
    (x : E S.X₁ T.X₁ 0) (y : E S.X₃ T.X₁ 1) : Prop :=
  ∃ a : S ⟶ T, elem _ _ a.τ₁ = x ∧ shift _ ht 0 (elem _ _ a.τ₃) = y

theorem square_exists (hs : S.ShortExact) (ht : T.ShortExact) [Injective T.X₂]
    (x : E S.X₁ T.X₁ 0) : ∃ y, square ht S x y := by
  haveI := hs.mono_f
  haveI := hs.epi_g
  obtain ⟨a,ha⟩ := (elem_bijective _ _).surjective x
  let b := Injective.factorThru (a ≫ T.f) S.f
  have hb : S.f ≫ b = a ≫ T.f := Injective.comp_factorThru _ _
  obtain ⟨c,hc⟩ := hs.exact.desc' (b ≫ T.g)
    (by rw [← Category.assoc,hb,Category.assoc,T.zero,comp_zero])
  exact ⟨_,⟨a,b,c,hb.symm,hc.symm⟩,ha,rfl⟩

theorem square_zero (hs : S.ShortExact) (ht : T.ShortExact)
    {y : E S.X₃ T.X₁ 1} (h : square ht S 0 y) : y = 0 := by
  haveI := hs.epi_g
  obtain ⟨a,ha,rfl⟩ := h
  have h₁ : a.τ₁ = 0 := (elem_bijective _ _).injective (ha.trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := hs.exact.desc' a.τ₂ (by rw [← a.comm₁₂,h₁,zero_comp])
  have h₃ : b ≫ T.g = a.τ₃ := (cancel_epi S.g).mp
    (by rw [← Category.assoc,hb,a.comm₂₃])
  exact (shift_exact _ ht 0 _).mpr ⟨elem _ _ b, by rw [elem_right,h₃]⟩

theorem square_map (hs : S.ShortExact) (ht : T.ShortExact) [Injective T.X₂] :
    ∃ d : E S.X₁ T.X₁ 0 →ₗ[R] E S.X₃ T.X₁ 1,
      ∀ x y, square ht S x y ↔ d x = y := by
  apply graph (square ht S) (square_exists hs ht) _ _ (square_zero hs ht)
  · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a+b, map_add _ _ _, by change shift _ ht 0 (elem _ _ (a.τ₃ + b.τ₃)) = _; rw [map_add,map_add]⟩
  · rintro r _ _ ⟨a,rfl,rfl⟩
    refine ⟨⟨r • a.τ₁,r • a.τ₂,r • a.τ₃,?_,?_⟩,map_smul _ _ _,?_⟩
    · rw [Linear.smul_comp, Linear.comp_smul, a.comm₁₂]
    · rw [Linear.smul_comp, Linear.comp_smul, a.comm₂₃]
    · change shift _ ht 0 (elem _ _ (r • a.τ₃)) = _
      rw [map_smul,map_smul]

theorem start (ht : T.ShortExact) [Injective T.X₂] : Nonempty (Boundary T.X₁ 0) := by
  haveI := ht.mono_f
  choose d hd using fun (S : ShortComplex M) (hs : S.ShortExact) ↦ square_map hs ht
  refine ⟨⟨d,?_,?_,?_⟩⟩
  · intro S S' hs hs' a x
    apply (hd S hs _ _).mp
    obtain ⟨b,hb,hb'⟩ := (hd S' hs' x _).mpr rfl
    refine ⟨a ≫ b,?_,?_⟩
    · rw [ShortComplex.comp_τ₁,← hb,elem_left]
    · rw [ShortComplex.comp_τ₃,← hb',← shift_left,elem_left]
  · intro S hs x
    apply (hd S hs _ _).mp
    obtain ⟨b,rfl⟩ := (elem_bijective _ _).surjective x
    refine ⟨⟨S.f ≫ b,b ≫ T.f,0,Category.assoc _ _ _,?_⟩, (elem_left _ _).symm, ?_⟩
    · rw [Category.assoc,T.zero,comp_zero,comp_zero]
    · change shift _ ht 0 (elem _ _ 0) = 0
      rw [map_zero,map_zero]
  · intro S hs y
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := shift_surjective _ ht 0 y
      obtain ⟨c,rfl⟩ := (elem_bijective _ _).surjective z
      rw [← shift_left,elem_left] at hy
      obtain ⟨u,hu⟩ := (shift_exact _ ht 0 _).mp hy
      obtain ⟨b,rfl⟩ := (elem_bijective _ _).surjective u
      rw [elem_right] at hu
      have e : b ≫ T.g = S.g ≫ c := (elem_bijective _ _).injective hu
      obtain ⟨a,ha⟩ := ht.exact.lift' (S.f ≫ b)
        (by rw [Category.assoc,e,← Category.assoc,S.zero,zero_comp])
      exact ⟨elem _ _ a, (hd S hs _ _).mp ⟨⟨a,b,c,ha,e⟩,rfl,rfl⟩⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,_,ha⟩ := (hd S hs x _).mpr rfl
      rw [← ha,← shift_left,elem_left,← a.comm₂₃,← elem_right]
      exact (shift_exact _ ht 0 _).mpr ⟨_,rfl⟩

theorem extended (a : X ⟶ X') [Mono a] (Y : M) [Injective Y] (n : ℕ) :
    Function.Surjective (pull a Y n) := by
  intro x
  cases n with
  | zero =>
    obtain ⟨f,rfl⟩ := (elem_bijective _ _).surjective x
    exact ⟨elem _ _ (Injective.factorThru f a), by rw [elem_left,Injective.comp_factorThru]⟩
  | succ n =>
    exact ⟨0, by rw [elem_zero X Y n x, map_zero]⟩

def across (ht : T.ShortExact) (D : Boundary T.X₃ n) (hs : S.ShortExact)
    (x : E S.X₁ T.X₁ (n+1)) (y : E S.X₃ T.X₁ (n+2)) : Prop :=
  ∃ z, shift _ ht n z = x ∧ shift _ ht (n+1) (D.δ S hs z) = y

theorem through (ht : T.ShortExact) [Injective T.X₂] (D : Boundary T.X₃ n) (hs : S.ShortExact) :
    ∃ d : E S.X₁ T.X₁ (n+1) →ₗ[R] E S.X₃ T.X₁ (n+2),
      ∀ x y, across ht D hs x y ↔ d x = y := by
  apply graph (across ht D hs)
  · intro x
    obtain ⟨z,hz⟩ := shift_surjective _ ht n x
    exact ⟨_,z,hz,rfl⟩
  · rintro _ _ _ _ ⟨z,rfl,rfl⟩ ⟨w,rfl,rfl⟩
    exact ⟨z+w,map_add _ _ _,by rw [map_add,map_add]⟩
  · rintro r _ _ ⟨z,rfl,rfl⟩
    exact ⟨r • z,map_smul _ _ _,by rw [map_smul,map_smul]⟩
  · rintro _ ⟨z,hz,rfl⟩
    haveI := hs.mono_f
    obtain ⟨x,hx⟩ := (shift_exact _ ht n z).mp hz
    obtain ⟨w,rfl⟩ := extended S.f T.X₂ n x
    rw [← hx,push_left,D.lower,map_zero]

theorem step (ht : T.ShortExact) [Injective T.X₂] (D : Boundary T.X₃ n) :
    Nonempty (Boundary T.X₁ (n+1)) := by
  choose d hd using fun (S : ShortComplex M) (hs : S.ShortExact) ↦ through ht D hs
  have comm (S : ShortComplex M) (hs : S.ShortExact) (z : E S.X₁ T.X₃ n) :
      d S hs (shift _ ht n z) = shift _ ht (n+1) (D.δ S hs z) :=
    (hd S hs _ _).mp ⟨z,rfl,rfl⟩
  refine ⟨⟨d,?_,?_,?_⟩⟩
  · intro S S' hs hs' a x
    obtain ⟨z,rfl⟩ := shift_surjective _ ht n x
    rw [← shift_left,comm,comm,D.natural hs hs',shift_left]
  · intro S hs x
    obtain ⟨z,rfl⟩ := shift_surjective _ ht n x
    rw [← shift_left,comm,D.lower,map_zero]
  · intro S hs y
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := shift_surjective _ ht (n+1) y
      rw [← shift_left] at hy
      have hz : pull S.g T.X₃ (n+1) z = 0 :=
        shift_injective _ ht n (hy.trans (map_zero _).symm)
      obtain ⟨x,rfl⟩ := (D.upper hs z).mp hz
      exact ⟨_,comm S hs x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := shift_surjective _ ht n x
      rw [comm,← shift_left,(D.upper hs _).mpr ⟨z,rfl⟩,map_zero]

theorem boundary_exists (Y : M) (n : ℕ) : Nonempty (Boundary Y n) := by
  induction n generalizing Y with
  | zero => exact start (envelope_exact Y)
  | succ n ih => exact step (envelope_exact Y) (ih (envelope Y).X₃).some

def chosen (Y : M) (n : ℕ) := (boundary_exists Y n).some

def connecting (Y : M) (n : ℕ) (hs : S.ShortExact) :
    classicalExt S.X₁ Y n →ₗ[R] classicalExt S.X₃ Y (n+1) :=
  (comparison S.X₃ Y _).hom.hom.comp
    (((chosen Y n).δ S hs).comp (comparison S.X₁ Y _).inv.hom)

theorem connecting_apply (Y : M) (n : ℕ) (hs : S.ShortExact) (x : classicalExt S.X₁ Y n) :
    connecting Y n hs x =
      (comparison S.X₃ Y _).hom ((chosen Y n).δ S hs ((comparison S.X₁ Y _).inv x)) := rfl

theorem connecting_left (Y : M) (n : ℕ) (hs : S.ShortExact) (hs' : S'.ShortExact) (a : S ⟶ S')
    (x : classicalExt S'.X₁ Y n) :
    connecting Y n hs (back a.τ₁ Y n x) = back a.τ₃ Y (n+1) (connecting Y n hs' x) := by
  rw [connecting_apply,connecting_apply,comparison_inv,comparison_left,(chosen Y n).natural hs hs']

theorem connecting_exact (Y : M) (n : ℕ) (hs : S.ShortExact) :
    Function.Exact (connecting Y n hs) (back S.g Y (n+1)) := by
  intro y
  constructor
  · intro hy
    have h : pull S.g Y (n+1) ((comparison _ _ _).inv y) = 0 := by
      rw [← comparison_inv, hy, map_zero]
    obtain ⟨z,hz⟩ := ((chosen Y n).upper hs _).mp h
    exact ⟨(comparison _ _ _).hom z, by
      rw [connecting_apply,Iso.hom_inv_id_apply,hz,Iso.inv_hom_id_apply]⟩
  · rintro ⟨x,rfl⟩
    rw [connecting_apply,comparison_left,((chosen Y n).upper hs _).mpr ⟨_,rfl⟩,map_zero]

theorem pull_add (a b : X ⟶ X') (Y : M) (n : ℕ) (x : E X' Y n) :
    pull (a+b) Y n x = pull a Y n x + pull b Y n x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f,rfl⟩ := (elem_bijective _ _).surjective x
    rw [elem_left,elem_left,elem_left,Preadditive.add_comp,map_add]
  | succ n ih =>
    let ht := envelope_exact Y
    change pull (a+b) (envelope Y).X₁ _ x =
       pull a (envelope Y).X₁ _ x + pull b (envelope Y).X₁ _ x
    obtain ⟨z,rfl⟩ := shift_surjective _ ht n x
    rw [← shift_left,← shift_left,← shift_left,ih,map_add]

theorem back_add (a b : X ⟶ X') (Y : M) (n : ℕ) (x : classicalExt X' Y n) :
    back (a+b) Y n x = back a Y n x + back b Y n x := by
  obtain ⟨z,rfl⟩ := (comparison X' Y n).toLinearEquiv.surjective x
  change back (a+b) Y n ((comparison _ _ _).hom z) =
    back a Y n ((comparison _ _ _).hom z) + back b Y n ((comparison _ _ _).hom z)
  rw [comparison_left,comparison_left,comparison_left,pull_add,map_add]

theorem back_comp {X'' : M} (a : X ⟶ X') (b : X' ⟶ X'') (Y : M) (n : ℕ)
    (x : classicalExt X'' Y n) :
    back (a ≫ b) Y n x = back a Y n (back b Y n x) := by
  unfold back
  rw [op_comp, Functor.map_comp]
  rfl

theorem back_id (X Y : M) (n : ℕ) (x : classicalExt X Y n) :
    back (𝟙 X) Y n x = x := by
  unfold back
  rw [op_id,CategoryTheory.Functor.map_id]
  rfl

end BUFM.SupportSequence
end

#print axioms BUFM.SupportSequence.connecting_left
#print axioms BUFM.SupportSequence.connecting_exact
#print axioms BUFM.SupportSequence.back_add



end


-- QuotientBoundary
section



/-! # The connecting homomorphism for two quotient modules -/
noncomputable section
namespace BUFM.SupportSequence
open CategoryTheory CategoryTheory.Limits
open scoped Classical ZeroObject
universe u
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4500

variable {R : Type u} [CommRing R]
local notation "M" => Mod R
variable {X X' Y Y' : Mod R} {S S' T : ShortComplex (Mod R)} {n : ℕ}

open BUFM.Geometry.Parameters.Punctured.Cohomology ModuleCat
variable {I J K I' J' : Ideal R}

def lower (h : I ≤ J) : residue I ⟶ residue J :=
  ofHom (I.mapQ J LinearMap.id h)

theorem lower_mk (h : I ≤ J) (x : R) :
    lower h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := rfl

theorem lower_eq (h : I ≤ I) : lower h = 𝟙 (residue I) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := I.mkQ_surjective x
  rfl

theorem lower_comp (h : I ≤ J) (k : J ≤ K) : lower h ≫ lower k = lower (h.trans k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := I.mkQ_surjective x
  rfl

def move (h : I ≤ J) (n : ℕ) : extGroup J n →ₗ[R] extGroup I n :=
  (back (lower h) (freeOne R) n).hom

theorem move_refl (h : I ≤ I) (x : extGroup I n) : move h n x = x := by
  change back (lower h) (freeOne R) n x = _
  rw [lower_eq,back_id]

theorem move_move (h : I ≤ J) (k : J ≤ K) (x : extGroup K n) :
    move h n (move k n x) = move (h.trans k) n x := by
  change back (lower h) (freeOne R) n (back (lower k) (freeOne R) n x) = _
  rw [← back_comp,lower_comp]
  rfl

abbrev pairMod (I J : Ideal R) := ModuleCat.of R ((R ⧸ I) × (R ⧸ J))

def into (I J : Ideal R) : residue (I ⊓ J) ⟶ pairMod I J :=
  ofHom ((lower (inf_le_left : I ⊓ J ≤ I)).hom.prod (-(lower inf_le_right).hom))

def sum (I J : Ideal R) : pairMod I J ⟶ residue (I ⊔ J) :=
  ofHom ((lower (le_sup_left : I ≤ I ⊔ J)).hom.coprod (lower le_sup_right).hom)

def seq (I J : Ideal R) : ShortComplex M :=
  ShortComplex.mk (into I J) (sum I J) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (I ⊓ J).mkQ_surjective x
    change Ideal.Quotient.mk (I ⊔ J) x +
      lower le_sup_right (-Ideal.Quotient.mk J x) = 0
    rw [map_neg, lower_mk, add_neg_cancel])

theorem exact_seq (I J : Ideal R) : (seq I J).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨x,y⟩ h
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    obtain ⟨y,rfl⟩ := J.mkQ_surjective y
    change Ideal.Quotient.mk (I ⊔ J) x + Ideal.Quotient.mk (I ⊔ J) y = 0 at h
    rw [← map_add, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
    refine ⟨Ideal.Quotient.mk (I ⊓ J) (x-u),Prod.ext ?_ ?_⟩
    · change Ideal.Quotient.mk I (x-u) = Ideal.Quotient.mk I x
      rw [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hu,sub_zero]
    · change -Ideal.Quotient.mk J (x-u) = Ideal.Quotient.mk J y
      rw [← map_neg,Ideal.Quotient.eq]
      have : -(x-u) - y = -v := by
        rw [neg_sub,sub_sub,← e]
        simp
      rw [this]
      exact J.neg_mem hv
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    obtain ⟨x,rfl⟩ := (I ⊓ J).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (I ⊓ J).mkQ_surjective y
    change (Ideal.Quotient.mk I x,-Ideal.Quotient.mk J x) =
      (Ideal.Quotient.mk I y,-Ideal.Quotient.mk J y) at h
    exact Ideal.Quotient.eq.mpr
      ⟨Ideal.Quotient.eq.mp (congrArg Prod.fst h), Ideal.Quotient.eq.mp (neg_injective (congrArg Prod.snd h))⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨x,rfl⟩ := (I ⊔ J).mkQ_surjective x
    refine ⟨(Ideal.Quotient.mk I x,0),?_⟩
    change Ideal.Quotient.mk (I ⊔ J) x + lower le_sup_right (0 : residue J) = _
    rw [map_zero,add_zero]
    rfl

def reducePair (h : I ≤ I') (k : J ≤ J') : pairMod I J ⟶ pairMod I' J' :=
  ofHom ((lower h).hom.prodMap (lower k).hom)

def mapSeq (h : I ≤ I') (k : J ≤ J') : seq I J ⟶ seq I' J' where
  τ₁ := lower (inf_le_inf h k)
  τ₂ := reducePair h k
  τ₃ := lower (sup_le_sup h k)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (I ⊓ J).mkQ_surjective x
    change (Ideal.Quotient.mk I' x,-Ideal.Quotient.mk J' x) =
      (Ideal.Quotient.mk I' x,lower k (-Ideal.Quotient.mk J x))
    rw [map_neg,lower_mk]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    obtain ⟨y,rfl⟩ := J.mkQ_surjective y
    change Ideal.Quotient.mk (I' ⊔ J') x + Ideal.Quotient.mk (I' ⊔ J') y =
      lower (sup_le_sup h k) (Ideal.Quotient.mk (I ⊔ J) x + Ideal.Quotient.mk (I ⊔ J) y)
    rw [map_add,lower_mk,lower_mk]

def join (I J : Ideal R) (n : ℕ) :
    extGroup (I ⊓ J) n →ₗ[R] extGroup (I ⊔ J) (n+1) :=
  connecting (freeOne R) n (exact_seq I J)

theorem join_move (h : I ≤ I') (k : J ≤ J') (x : extGroup (I' ⊓ J') n) :
    join I J n (move (inf_le_inf h k) n x) =
      move (sup_le_sup h k) (n+1) (join I' J' n x) :=
  connecting_left (freeOne R) n (exact_seq I J) (exact_seq I' J') (mapSeq h k) x

def p₁ (I J : Ideal R) : pairMod I J ⟶ residue I := ofHom (LinearMap.fst _ _ _)
def p₂ (I J : Ideal R) : pairMod I J ⟶ residue J := ofHom (LinearMap.snd _ _ _)
def i₁ (I J : Ideal R) : residue I ⟶ pairMod I J := ofHom (LinearMap.inl _ _ _)
def i₂ (I J : Ideal R) : residue J ⟶ pairMod I J := ofHom (LinearMap.inr _ _ _)

theorem i₁_sum (I J : Ideal R) : i₁ I J ≫ sum I J = lower le_sup_left := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change lower le_sup_left x + lower le_sup_right (0 : residue J) = (lower le_sup_left x : residue (I ⊔ J))
  rw [map_zero,add_zero]

theorem i₂_sum (I J : Ideal R) : i₂ I J ≫ sum I J = lower le_sup_right := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change lower le_sup_left (0 : residue I) + lower le_sup_right x = (lower le_sup_right x : residue (I ⊔ J))
  rw [map_zero,zero_add]

theorem split_sum (I J : Ideal R) :
    sum I J = (p₁ I J ≫ lower le_sup_left) + (p₂ I J ≫ lower le_sup_right) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem join_exact (I J : Ideal R) (n : ℕ) (y : extGroup (I ⊔ J) (n+1)) :
    move le_sup_left (n+1) y = (0 : extGroup I (n+1)) ∧
    move le_sup_right (n+1) y = (0 : extGroup J (n+1)) ↔
    ∃ x, join I J n x = y := by
  have h : back (sum I J) (freeOne R) (n+1) y = 0 ↔ ∃ x, join I J n x = y :=
    connecting_exact (freeOne R) n (exact_seq I J) y
  rw [← h]
  change back (lower le_sup_left : residue I ⟶ residue (I ⊔ J)) (freeOne R) (n+1) y = 0 ∧
    back (lower le_sup_right : residue J ⟶ residue (I ⊔ J)) (freeOne R) (n+1) y = 0 ↔ _
  constructor
  · rintro ⟨hi,hj⟩
    rw [split_sum,back_add,back_comp,back_comp,hi,hj,map_zero,map_zero,zero_add]
  · intro e
    constructor
    · rw [← i₁_sum,back_comp,e,map_zero]
    · rw [← i₂_sum,back_comp,e,map_zero]

end BUFM.SupportSequence
end

#print axioms BUFM.SupportSequence.join_move
#print axioms BUFM.SupportSequence.join_exact


end


-- PowersCocone
section




/-! # Representatives, change of support and descent on the powers diagram -/
noncomputable section
namespace BUFM.SupportSequence
open CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open BUFM.Geometry.Parameters.Punctured.Cohomology
open localCohomology
open scoped Classical ZeroObject
universe u
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4500

variable {R : Type u} [CommRing R]
variable {I J K : Ideal R} {n t s r : ℕ}

abbrev terms (I : Ideal R) (n : ℕ) := diagram (idealPowersDiagram I) n
abbrev evaluated (I : Ideal R) (n : ℕ) :=
  terms I n ⋙ (evaluation (Mod R) (Mod R)).obj (freeOne R)

def leg (I : Ideal R) (n t : ℕ) : extGroup (I^t) n →ₗ[R] groups I n :=
  have := hasColimitDiagram (idealPowersDiagram I) n
  ((colimit.ι (terms I n) (op (op t))).app (freeOne R)).hom

def evaluatedCone (I : Ideal R) (n : ℕ) : Cocone (evaluated I n) :=
  have := hasColimitDiagram (idealPowersDiagram I) n
  ((evaluation (Mod R) (Mod R)).obj (freeOne R)).mapCocone (colimit.cocone (terms I n))

def evaluatedLimit (I : Ideal R) (n : ℕ) : IsColimit (evaluatedCone I n) :=
  have := hasColimitDiagram (idealPowersDiagram I) n
  isColimitOfPreserves ((evaluation (Mod R) (Mod R)).obj (freeOne R))
    (colimit.isColimit (terms I n))

local instance small_preserves (R : Type u) [CommRing R] :
    PreservesFilteredColimitsOfSize.{0,0} (forget (Mod R)) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u,u} _

theorem represented (x : groups I n) : ∃ t : ℕ, ∃ a, leg I n t a = x := by
  obtain ⟨j,y,hy⟩ := Concrete.isColimit_exists_rep (evaluated I n) (evaluatedLimit I n) x
  exact ⟨j.unop.unop,y,hy⟩

theorem eventually_zero (a : extGroup (I^t) n) (h : leg I n t a = 0) :
    ∃ (s : ℕ) (e : t ≤ s), move (Ideal.pow_le_pow_right e : I^s ≤ I^t) n a = 0 := by
  obtain ⟨j,f,g,he⟩ :=
    Concrete.isColimit_exists_of_rep_eq.{u} (evaluated I n) (evaluatedLimit I n)
      (i:=op (op t)) (j:=op (op t)) a 0 (h.trans (map_zero (leg I n t)).symm)
  rw [map_zero] at he
  exact ⟨j.unop.unop,f.unop.unop.down.down,he⟩

theorem leg_move (h : t ≤ s) (a : extGroup (I^t) n) :
    leg I n s (move (Ideal.pow_le_pow_right h) n a) = leg I n t a := by
  have w := (evaluatedCone I n).w (homOfLE h).op.op
  exact congrArg (fun f ↦ f a) w

theorem restriction_leg (h : I ≤ J) (a : extGroup (J^t) n) :
    restriction h n (leg J n t a) = leg I n t (move (pow_le_pow_left' h t) n a) := by
  have := hasColimitDiagram (idealPowersDiagram I) n
  have := hasColimitDiagram (idealPowersDiagram J) n
  have w := NatTrans.congr_app (ι_colimMap (pullExt h n) (op (op t))) (freeOne R)
  exact congrArg (fun f ↦ f a) w

theorem descend {Z : Mod R} (I : Ideal R) (n : ℕ)
    (g : ∀ t : ℕ, extGroup (I^t) n →ₗ[R] Z)
    (hg : ∀ {t s : ℕ} (h : t ≤ s) (x : extGroup (I^t) n),
      g s (move (Ideal.pow_le_pow_right h) n x) = g t x) :
    ∃ d : groups I n →ₗ[R] Z, ∀ (t : ℕ) (x : extGroup (I^t) n), d (leg I n t x) = g t x := by
  let B : Cocone (evaluated I n) := {
    pt := Z
    ι := {
      app := fun j ↦ ofHom (g j.unop.unop)
      naturality := by
        intro i j f
        rw [Functor.const_obj_map]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact hg f.unop.unop.down.down x } }
  refine ⟨((evaluatedLimit I n).desc B).hom,fun t x ↦ ?_⟩
  exact congrArg (fun f ↦ f x) ((evaluatedLimit I n).fac B (op (op t)))

end BUFM.SupportSequence
end
#print axioms BUFM.SupportSequence.represented
#print axioms BUFM.SupportSequence.eventually_zero
#print axioms BUFM.SupportSequence.restriction_leg
#print axioms BUFM.SupportSequence.descend


end


-- IntersectionPowers
section



/-! # Cofinality for intersection powers and the map on supports -/
noncomputable section
namespace BUFM.SupportSequence
open CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open BUFM.Geometry.Parameters.Punctured.Cohomology
open localCohomology
open scoped Classical ZeroObject
universe u
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4500

variable {R : Type u} [CommRing R]
variable {I J K : Ideal R} {n t s r : ℕ}

/-- Artin–Rees is applied to the fixed submodule J^t of R. -/
theorem inter_cofinal [IsNoetherianRing R] (I J : Ideal R) (t : ℕ) :
    ∃ s : ℕ, t ≤ s ∧ I^s ⊓ J^s ≤ (I ⊓ J)^t := by
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul (J^t)
  refine ⟨t+k,Nat.le_add_right _ _,?_⟩
  have e := hk (t+k) (Nat.le_add_left _ _)
  simp only [Ideal.smul_eq_mul,Ideal.mul_top,Nat.add_sub_cancel] at e
  calc
    I^(t+k) ⊓ J^(t+k) ≤ I^(t+k) ⊓ J^t := inf_le_inf_left _ (Ideal.pow_le_pow_right (Nat.le_add_right _ _))
    _ = I^t * (I^k ⊓ J^t) := e
    _ ≤ I^t * J^t := Ideal.mul_mono le_rfl inf_le_right
    _ = (I*J)^t := (mul_pow I J t).symm
    _ ≤ (I ⊓ J)^t := pow_le_pow_left' Ideal.mul_le_inf _

theorem deep (I J : Ideal R) (t : ℕ) : (I ⊔ J)^(t+t) ≤ I^t ⊔ J^t :=
  Ideal.sup_pow_add_le_pow_sup_pow

theorem less (I J : Ideal R) (h : t ≤ s) : I^s ⊓ J^s ≤ I^t ⊓ J^t :=
  inf_le_inf (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)

theorem above (I J : Ideal R) (h : t ≤ s) : I^s ⊔ J^s ≤ (I ⊔ J)^t :=
  (sup_le (pow_le_pow_left' le_sup_left s) (pow_le_pow_left' le_sup_right s)).trans
    (Ideal.pow_le_pow_right h)

theorem below (I J : Ideal R) (t : ℕ) : (I ⊓ J)^t ≤ I^t ⊓ J^t :=
  le_inf (pow_le_pow_left' inf_le_left t) (pow_le_pow_left' inf_le_right t)

def send (I J : Ideal R) (n t : ℕ) :
    extGroup (I^t ⊓ J^t) n →ₗ[R] groups (I ⊔ J) (n+1) :=
  (leg (I ⊔ J) (n+1) (t+t)).comp
    ((move (deep I J t) (n+1)).comp (join (I^t) (J^t) n))

theorem send_apply (x : extGroup (I^t ⊓ J^t) n) :
    send I J n t x =
      leg (I ⊔ J) (n+1) (t+t) (move (deep I J t) (n+1) (join (I^t) (J^t) n x)) := rfl

theorem send_later (h : t ≤ s) (x : extGroup (I^t ⊓ J^t) n) :
    send I J n s (move (less I J h) n x) = send I J n t x := by
  rw [send_apply,send_apply]
  unfold less
  rw [join_move (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h),move_move,← leg_move (Nat.add_le_add h h)
    (move (deep I J t) _ (join _ _ _ x)),move_move]

theorem send_equal {K : Ideal R} (h : I^t ⊓ J^t ≤ K) (k : I^s ⊓ J^s ≤ K)
    (x : extGroup K n) :
    send I J n t (move h n x) = send I J n s (move k n x) := by
  rw [← send_later (le_max_left t s) (move h n x),
    ← send_later (le_max_right t s) (move k n x),move_move,move_move]

variable [IsNoetherianRing R]

def depth (I J : Ideal R) (t : ℕ) : ℕ := (inter_cofinal I J t).choose

theorem reaches (I J : Ideal R) (t : ℕ) :
    I^(depth I J t) ⊓ J^(depth I J t) ≤ (I ⊓ J)^t :=
  (inter_cofinal I J t).choose_spec.2

def layer (I J : Ideal R) (n t : ℕ) :
    extGroup ((I ⊓ J)^t) n →ₗ[R] groups (I ⊔ J) (n+1) :=
  (send I J n (depth I J t)).comp (move (reaches I J t) n)

theorem layer_def (x : extGroup ((I ⊓ J)^t) n) :
    layer I J n t x = send I J n (depth I J t) (move (reaches I J t) n x) := rfl

theorem layers (h : t ≤ s) (x : extGroup ((I ⊓ J)^t) n) :
    layer I J n s (move (Ideal.pow_le_pow_right h) n x) = layer I J n t x := by
  rw [layer_def,layer_def,move_move]
  exact send_equal _ _ _

theorem on_quotients (I J : Ideal R) (n : ℕ) :
    ∃ d : groups (I ⊓ J) n →ₗ[R] groups (I ⊔ J) (n+1),
      ∀ t x, d (leg (I ⊓ J) n t x) = layer I J n t x :=
  descend (Z:=groups (I ⊔ J) (n+1)) _ _ _ fun h x ↦ layers h x

def delta (I J : Ideal R) (n : ℕ) :
    groups (I ⊓ J) n →ₗ[R] groups (I ⊔ J) (n+1) :=
  (on_quotients I J n).choose

theorem delta_leg (x : extGroup ((I ⊓ J)^t) n) :
    delta I J n (leg (I ⊓ J) n t x) = layer I J n t x :=
  (on_quotients I J n).choose_spec t x

theorem delta_send (x : extGroup (I^t ⊓ J^t) n) :
    delta I J n (leg (I ⊓ J) n t (move (below I J t) n x)) = send I J n t x := by
  rw [delta_leg,layer_def,move_move]
  have h : t ≤ depth I J t := (inter_cofinal I J t).choose_spec.1
  exact send_later h x

theorem killed (x : extGroup (I^t ⊓ J^t) n) :
    pair I J (n+1) (send I J n t x) = 0 := by
  obtain ⟨hi,hj⟩ := (join_exact (I^t) (J^t) n _).mpr ⟨x,rfl⟩
  have h : t ≤ t+t := Nat.le_add_right _ _
  rw [send_apply]
  apply Prod.ext
  · change restriction le_sup_left (n+1) _ = (0 : groups I (n+1))
    rw [restriction_leg,move_move]
    have e := congrArg (move (Ideal.pow_le_pow_right h : I^(t+t) ≤ I^t) (n+1)) hi
    rw [move_move,map_zero] at e
    rw [e,map_zero]
  · change restriction le_sup_right (n+1) _ = (0 : groups J (n+1))
    rw [restriction_leg,move_move]
    have e := congrArg (move (Ideal.pow_le_pow_right h : J^(t+t) ≤ J^t) (n+1)) hj
    rw [move_move,map_zero] at e
    rw [e,map_zero]

theorem lift_leg (x : extGroup ((I ⊔ J)^t) (n+1))
    (h : pair I J (n+1) (leg (I ⊔ J) (n+1) t x) = 0) :
    ∃ z, delta I J n z = leg (I ⊔ J) (n+1) t x := by
  have hi : restriction (le_sup_left : I ≤ I ⊔ J) _ (leg (I ⊔ J) _ t x) = 0 :=
    congrArg Prod.fst h
  have hj : restriction (le_sup_right : J ≤ I ⊔ J) _ (leg (I ⊔ J) _ t x) = 0 :=
    congrArg Prod.snd h
  rw [restriction_leg] at hi hj
  obtain ⟨a,ha,ea⟩ := eventually_zero _ hi
  obtain ⟨b,hb,eb⟩ := eventually_zero _ hj
  let s := max a b
  have hs : t ≤ s := ha.trans (le_max_left _ _)
  have e : ∃ y, join (I^s) (J^s) n y = move (above I J hs) (n+1) x := by
    apply (join_exact _ _ _ _).mp
    constructor
    · have e := congrArg (move (Ideal.pow_le_pow_right (le_max_left a b) : I^s ≤ I^a) (n+1)) ea
      rw [move_move,move_move,map_zero] at e
      rw [move_move]
      exact e
    · have e := congrArg (move (Ideal.pow_le_pow_right (le_max_right a b) : J^s ≤ J^b) (n+1)) eb
      rw [move_move,move_move,map_zero] at e
      rw [move_move]
      exact e
  obtain ⟨y,hy⟩ := e
  refine ⟨leg (I ⊓ J) n s (move (below I J s) n y),?_⟩
  rw [delta_send,send_apply,hy,move_move]
  exact leg_move (hs.trans (Nat.le_add_right s s)) x

theorem exact_delta (I J : Ideal R) (n : ℕ) :
    Function.Exact (delta I J n) (pair I J (n+1)) := by
  intro y
  constructor
  · intro h
    obtain ⟨t,x,rfl⟩ := represented y
    exact lift_leg x h
  · rintro ⟨x,rfl⟩
    obtain ⟨t,z,rfl⟩ := represented x
    rw [delta_leg,layer_def]
    exact killed _

theorem mayer_vietoris (R : Type u) [CommRing R] [IsNoetherianRing R] :
    MayerVietoris R :=
  fun I J n ↦ ⟨delta I J n,exact_delta I J n⟩

end BUFM.SupportSequence
end

#print axioms BUFM.SupportSequence.mayer_vietoris


end


-- ExteriorProduct
section



/-! # Constructing the relative exterior maps by short horizontal transport -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace Blocks
open Pencil
variable {m : ℕ} [NeZero m] {J : Type v} [Fintype J] (hc : Fintype.card J = m)
variable [T2Space (Pencil.Variety id m J)] [FiniteDimensional ℝ E] {g : I → C((Pencil.Variety id m J),(Pencil.Variety id m J))}
  (A : Blocks E (Pencil.parameter id m J) g ε R) (h : SmallEnough hc A.holes ε)

include h in
theorem can_finish (t : ↥disc) (x : A.chart.ball.exterior g) :
    feasible hc (diskAtOne ε t) (A.approach t x.val) :=
  h _ (A.approach_out t x).1 (A.approach_out t x).2 _ (small_on_disk A.chart.base t)

include h in
theorem stationary (t : ↥disc) (x : A.chart.ball.exterior g)
    (e : (Pencil.parameter id m J) (A.approach t x.val) = diskAtOne ε t) :
    localSend hc (diskAtOne ε t) (A.approach t x.val) = A.approach t x.val := by
  have hf := A.can_finish hc h t x
  rw [← e] at hf ⊢
  exact localSend_self hc _ hf

def finish [Finite I] (h : SmallEnough hc A.holes ε) : A.chart.ball.Product g where
  extend := ⟨fun q ↦ localSend hc (diskAtOne ε q.1) (A.approach q.1 q.2.val),
    (localSend_continuous hc).comp_continuous
      (((diskAtOne ε).continuous.comp continuous_fst).prodMk A.approach_continuous)
      (fun q ↦ A.can_finish hc h q.1 q.2)⟩
  over t x := localSend_over hc _ (A.can_finish hc h t x)
  initial x := (A.stationary hc h _ x (by rw [A.approach_initial];exact x.prop.1)).trans
    (A.approach_initial x.val)
  face i t z hz x e := by
    have e' : x.val = (A.copy i).f z.val := e
    have he : (Pencil.parameter id m J) (A.approach t x.val) = diskAtOne ε t := by
      rw [e']
      exact A.face_over i t z hz
    exact (A.stationary hc h t x he).trans
      ((congrArg (A.approach t) e').trans (A.approach_face i t z hz))

end Blocks
end BUFM.Singular
end

end


-- OrbitTensor
section



/-! # Injectivity tested on relations at one orbit -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open scoped TensorProduct
open Polynomial Algebra.TensorProduct
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {M : Type t} [Field M] [Algebra k M]

universe w s
variable {Y : Type w} [Field Y] [Algebra k Y] (i : R →ₐ[k] Y) (j : M →ₐ[k] Y)
  {G : Type s} [Group G] (ρ : G →* (Y ≃+* Y)) (t : M)
  {S : Finset Y} (hS : ∀ a : Y, a ∈ S ↔ ∃ g : G, ρ g (j t) = a)
  (fixed : ∀ c : Y, (∀ g, ρ g c = c) → c ∈ Set.range (algebraMap k Y))
  (stab : ∀ g : G, ρ g (j t) = j t → ∀ a, ρ g (j a) = j a)

include hS fixed stab in
theorem short_representations (a : M) :
    ∃ f : k[X], f.degree < S.card ∧ f.eval₂ (algebraMap k M) t = a := by
  obtain ⟨f,hf,he⟩ := interpolate_over_fixed ρ hS (algebraMap k Y) fixed
    (fun g hg ↦ stab g hg a)
  refine ⟨f,hf,j.injective ?_⟩
  change j.toRingHom (f.eval₂ (algebraMap k M) t) = _
  rw [hom_eval₂,show j.toRingHom.comp (algebraMap k M) = algebraMap k Y from
    RingHom.ext (fun x ↦ j.commutes x)]
  exact he

include hS fixed stab in
theorem tensor_injective (hi : Function.Injective i)
    (move : ∀ f : R[X], (f.map i.toRingHom).eval (j t) = 0 →
      ∀ g, (f.map i.toRingHom).eval (ρ g (j t)) = 0) :
    Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)) := by
  let l : R ⊗[k] M →ₐ[k] Y := Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)
  apply (injective_iff_map_eq_zero' l).mpr
  intro x
  refine ⟨?_,by rintro rfl; exact map_zero _⟩
  intro hx
  obtain ⟨f,hf,he⟩ := polynomial_tensor t (short_representations j ρ t hS fixed stab) x
  have hl : l.toRingHom.comp includeLeftRingHom = i.toRingHom := by
    ext1 b
    change i b * j 1 = i b
    rw [map_one,mul_one]
  have hr : l.toRingHom ((1:R) ⊗ₜ[k] t) = j t := by
    change i 1 * j t = j t
    rw [map_one,one_mul]
  have hz : l.toRingHom (f.eval₂ includeLeftRingHom ((1:R) ⊗ₜ[k] t)) = 0 :=
    (congrArg l he).trans hx
  rw [hom_eval₂,hl,hr,eval₂_eq_eval_map] at hz
  have hu := zero_polynomial ρ hS (ι:=i.toRingHom) hi f hf (move f hz)
  rw [← he,hu,eval₂_zero]

end BUFM.FixedField
end

end


-- RelativeTensor
section




/-! # From an algebraic intersection to all finite relative comparisons -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open scoped TensorProduct
open Polynomial Algebra.TensorProduct
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {M : Type t} [Field M] [Algebra k M]

universe w s
variable {Y : Type w} [Field Y] [Algebra k Y] (i : R →ₐ[k] Y) (j : M →ₐ[k] Y)
  {G : Type s} [Group G] (ρ : G →* (Y ≃+* Y))

universe b c
theorem relative_test {K : Type b} [Field K] [CharZero K]
    {A : Type c} [Field A] [Algebra K A] [Algebra.IsAlgebraic K A] [IsAlgClosed A]
    (L : IntermediateField K A) [FiniteDimensional K L] (σ : A →+* Y) (ν : G → A ≃ₐ[K] A)
    (base : K →+* R) (hi : Function.Injective i)
    (hc : ∀ a, i (base a) = σ (algebraMap K A a))
    (nat : ∀ g x, ρ g (σ x) = σ (ν g x))
    (hf : ∀ c : Y, (∀ g, ρ g c = c) → c ∈ Set.range (algebraMap k Y))
    (sec : ∀ a : L, ∃ b : M, j b = σ a.val)
    (he : ∀ g, ν g ∈ L.fixingSubgroup → ∀ y, ρ g (j y) = j y)
    (ratio : ∀ a : A, ∀ b c : R, i c ≠ 0 → σ a * i c = i b → ∀ g, ν g a = a) :
    Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)) := by
  obtain ⟨z,hz⟩ := stabilizer_generator L
  obtain ⟨t,ht⟩ := sec z
  let S := (finite_orbit L σ ν z).toFinset
  have hS (a : Y) : a ∈ S ↔ ∃ g, ρ g (j t) = a := by
    simp only [S,Set.Finite.mem_toFinset,Set.mem_range,ht,nat]
  have stab (g : G) (hg : ρ g (j t) = j t) : ∀ y, ρ g (j y) = j y := by
    rw [ht,nat] at hg
    exact he g (hz (ν g) (σ.injective hg))
  refine tensor_injective i j ρ t hS hf stab hi ?_
  intro f h g
  rw [ht] at h ⊢
  apply move_relations σ i.toRingHom hi base hc (ρ g).toRingHom _ z.val f h
  intro a b c hn he'
  exact (nat g a).trans (congrArg σ (ratio a b c hn he' g))

end BUFM.FixedField
end

end


-- AlgebraicPreimage
section




/-! # The algebraic subfield of an ambient characteristic-zero field -/

noncomputable section
namespace BUFM.FixedField
open scoped Classical TensorProduct
open Polynomial Algebra.TensorProduct
set_option maxHeartbeats 2000000
universe u v w t s
variable {K : Type u} [Field K] {A : Type v} [Field A] [Algebra K A]
    [IsAlgClosed A] [Algebra.IsAlgebraic K A]
    {Y : Type w} [Field Y] [Algebra K Y]

omit [Algebra.IsAlgebraic K A] in
theorem algebraic_preimage (σ : A →ₐ[K] Y) {x : Y} (hx : IsAlgebraic K x) :
    ∃ a, σ a = x := by
  letI : Algebra A Y := σ.toAlgebra
  letI : IsScalarTower K A Y := IsScalarTower.of_algebraMap_eq (fun y ↦ (σ.commutes y).symm)
  let E := IntermediateField.adjoin A ({x} : Set Y)
  haveI : FiniteDimensional A E := IntermediateField.adjoin.finiteDimensional
    (hx.isIntegral.tower_top)
  have h : x ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E] at h
  exact IntermediateField.mem_bot.mp h

omit [Algebra.IsAlgebraic K A] in
theorem algebraic_lift (σ : A →ₐ[K] Y) (L : IntermediateField K Y) [FiniteDimensional K L] :
    ∃ j : L →ₐ[K] A, ∀ a, σ (j a) = a.val := by
  choose j hj using fun a : L ↦ algebraic_preimage σ
    ((Algebra.IsIntegral.isIntegral a).map L.val |>.isAlgebraic)
  have hi : Function.Injective σ := σ.injective
  let φ : L →ₐ[K] A :=
    { toFun := j
      map_one' := hi (by simp only [hj,map_one])
      map_zero' := hi (by simp only [hj,map_zero])
      map_add' := fun a b ↦ hi (by simp only [hj,map_add])
      map_mul' := fun a b ↦ hi (by simp only [hj,map_mul])
      commutes' := fun c ↦ hi (by rw [hj,σ.commutes];exact L.val.commutes c) }
  exact ⟨φ,hj⟩

end BUFM.FixedField
end

end


-- InertiaJoin
section


/-! # Interpolation on the inertia orbit for a possibly nonnormal subextension -/

noncomputable section
namespace BUFM.FixedField
open scoped Classical TensorProduct
open Polynomial Algebra.TensorProduct
set_option maxHeartbeats 2000000
universe u v w t s
variable {K : Type u} [Field K] {A : Type v} [Field A] [Algebra K A]
    [IsAlgClosed A] [Algebra.IsAlgebraic K A]
    {Y : Type w} [Field Y] [Algebra K Y]

variable {M : Type t} [Field M] [Algebra K M] (j : M →ₐ[K] A)
    (I : Subgroup (A ≃ₐ[K] A)) 

def viaSubgroup (H : Subgroup (A ≃ₐ[K] A)) : H →* (A ≃+* A) where
  toFun g := g.val.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsGalois K A]
/- The invariants under inertia and the stabilizer of the embedded field
are precisely its unramified part. -/
omit [IsAlgClosed A] [Algebra.IsAlgebraic K A] in
theorem fixed_by_join (U : Subfield M)
    (hu : ∀ a, (∀ i : I, i.val (j a) = j a) → a ∈ U) (z : A)
    (hz : ∀ g, viaSubgroup (I ⊔ j.fieldRange.fixingSubgroup) g z = z) :
    z ∈ Set.range (j.toRingHom.comp U.subtype) := by
  have he : z ∈ j.fieldRange := by
    rw [←InfiniteGalois.fixedField_fixingSubgroup j.fieldRange,
      IntermediateField.mem_fixedField_iff]
    exact fun g hg ↦ hz ⟨g,Subgroup.mem_sup_right hg⟩
  obtain ⟨a,rfl⟩ := he
  exact ⟨⟨a,hu a fun i ↦ hz ⟨i.val,Subgroup.mem_sup_left i.prop⟩⟩,rfl⟩

omit [IsAlgClosed A] [Algebra.IsAlgebraic K A] [IsGalois K A] in
theorem orbit_join [I.Normal] (z : M) (a : A) :
    (∃ i : I, i.val (j z) = a) ↔
      ∃ g, viaSubgroup (I ⊔ j.fieldRange.fixingSubgroup) g (j z) = a := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.val,Subgroup.mem_sup_left i.prop⟩,rfl⟩
  · rintro ⟨⟨g,hg⟩,rfl⟩
    change g ∈ ((I ⊔ j.fieldRange.fixingSubgroup : Subgroup (A ≃ₐ[K] A)) : Set _) at hg
    rw [Subgroup.normal_mul] at hg
    obtain ⟨u,hu,v,hv,rfl⟩ := hg
    have he := (j.fieldRange.mem_fixingSubgroup_iff v).mp hv (j z) ⟨z,rfl⟩
    exact ⟨⟨u,hu⟩,congrArg u he.symm⟩

omit [IsAlgClosed A] [Algebra.IsAlgebraic K A] in
theorem short_on_orbit [I.Normal] (U : Subfield M)
    (hu : ∀ a, (∀ i : I, i.val (j a) = j a) → a ∈ U)
    (z : M) (hz : ∀ g : A ≃ₐ[K] A, g (j z) = j z → g ∈ j.fieldRange.fixingSubgroup)
    {S : Finset A} (hS : ∀ a : A, a ∈ S ↔ ∃ i : I, i.val (j z) = a) (a : M) :
    ∃ f : U[X], f.degree < S.card ∧ f.eval₂ (algebraMap U M) z = a := by
  let H := I ⊔ j.fieldRange.fixingSubgroup
  have hF (x : A) : x ∈ S ↔ ∃ g, viaSubgroup H g (j z) = x :=
    (hS x).trans (orbit_join j I z x)
  have h (g : H) (he : viaSubgroup H g (j z) = j z) : viaSubgroup H g (j a) = j a :=
    (j.fieldRange.mem_fixingSubgroup_iff _).mp (hz g.val he) _ ⟨a,rfl⟩
  obtain ⟨f,hf,he⟩ := interpolate_over_fixed (viaSubgroup H) hF
    (j.toRingHom.comp U.subtype) (fixed_by_join j I U hu) h
  refine ⟨f,hf,j.injective ?_⟩
  change j.toRingHom (f.eval₂ U.subtype z) = _
  rw [hom_eval₂]
  exact he

end BUFM.FixedField
end

end


-- ShortEvaluation
section


/-! # Tensor injectivity by evaluation at a finite set in a second field -/

noncomputable section
namespace BUFM.FixedField
open scoped Classical TensorProduct
open Polynomial Algebra.TensorProduct
set_option maxHeartbeats 2000000
universe u v w t s
variable {k₀ : Type u} [Field k₀] {R : Type v} [CommRing R] [Algebra k₀ R]
    {M : Type t} [Field M] [Algebra k₀ M]
    {T : Type s} [Field T] [Algebra k₀ T]
    (i : R →ₐ[k₀] T) (j : M →ₐ[k₀] T) (z : M)

theorem injective_of_short {B : Type w} {S : Finset B} (σ : B → T) (hσ : Function.Injective σ)
    (hi : Function.Injective i)
    (short : ∀ a : M, ∃ f : k₀[X], f.degree < S.card ∧ f.eval₂ (algebraMap k₀ M) z = a)
    (move : ∀ f : R[X], (f.map i.toRingHom).eval (j z) = 0 →
      ∀ b ∈ S, (f.map i.toRingHom).eval (σ b) = 0) :
    Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)) := by
  let l : R ⊗[k₀] M →ₐ[k₀] T := Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all _ _)
  apply (injective_iff_map_eq_zero' l).mpr
  intro x
  refine ⟨?_,by rintro rfl; exact map_zero _⟩
  intro hx
  obtain ⟨f,hf,he⟩ := polynomial_tensor z short x
  have hl : l.toRingHom.comp includeLeftRingHom = i.toRingHom := by
    ext1 b
    change i b * j 1 = i b
    rw [map_one,mul_one]
  have hr : l.toRingHom ((1:R) ⊗ₜ[k₀] z) = j z := by
    change i 1 * j z = j z
    rw [map_one,one_mul]
  have hz : l.toRingHom (f.eval₂ includeLeftRingHom ((1:R) ⊗ₜ[k₀] z)) = 0 :=
    (congrArg l he).trans hx
  rw [hom_eval₂,hl,hr,eval₂_eq_eval_map] at hz
  have hu : f.map i.toRingHom = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (S.image σ)
    · rw [Finset.card_image_of_injective _ hσ]
      exact degree_map_le.trans_lt hf
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact move f hz b hb
  have hv := Polynomial.map_injective i.toRingHom hi (hu.trans (Polynomial.map_zero _).symm)
  rw [← he,hv,eval₂_zero]

end BUFM.FixedField
end

end


-- FiniteFromIntersection
section




/-! # Finite scalar extension from an algebraic intersection with inertial fixed elements -/

noncomputable section
namespace BUFM.FixedField
open scoped Classical TensorProduct
open Polynomial Algebra.TensorProduct
set_option maxHeartbeats 2000000
universe u v w t s
variable {K : Type u} [Field K] {A : Type v} [Field A] [Algebra K A]
    [IsAlgClosed A] [Algebra.IsAlgebraic K A]
    {Y : Type w} [Field Y] [Algebra K Y]

variable [CharZero K] [IsGalois K A]
    (σ : A →ₐ[K] Y) (I : Subgroup (A ≃ₐ[K] A)) [I.Normal]
    (ρ : I → Y →+* Y) (hn : ∀ g a, ρ g (σ a) = σ (g.val a))
    {R : Type s} [CommRing R] (ι : R →+* Y) (hi : Function.Injective ι)
    (base : K →+* R) (hc : ∀ z, ι (base z) = σ (algebraMap K A z))

include hn hi hc in
theorem finite_of_ratios
    (ratio : ∀ a : A, ∀ b c : R, ι c ≠ 0 → σ a * ι c = ι b → ∀ g : I, g.val a = a) :
    onFinite ι ρ K := by
  intro L hL i₀ hi₀
  let U := unramifiedPart ρ L
  obtain ⟨j,hj⟩ := algebraic_lift σ L
  letI : FiniteDimensional K j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional
  obtain ⟨z,hz⟩ := stabilizer_generator j.fieldRange
  obtain ⟨t,ht⟩ := z.prop
  change j t = z.val at ht
  have hs (g : A ≃ₐ[K] A) (he : g (j t) = j t) : g ∈ j.fieldRange.fixingSubgroup := by
    apply hz
    rwa [←ht]
  have hu (a : L) (ha : ∀ i : I, i.val (j a) = j a) : a ∈ U := by
    intro g
    change ρ g a.val = a.val
    rw [←hj,hn,ha]
  let S := (finite_orbit j.fieldRange id (fun i : I ↦ i.val) z).toFinset
  have hS (a : A) : a ∈ S ↔ ∃ g : I, g.val (j t) = a := by
    simp only [S,Set.Finite.mem_toFinset,Set.mem_range,ht,id_eq]
  letI : Algebra U R := i₀.toAlgebra
  letI : Algebra U Y := (baseField ρ L).toAlgebra
  let i : R →ₐ[U] Y := ⟨ι,hi₀⟩
  let l : L →ₐ[U] Y := ⟨L.val.toRingHom,fun _ ↦ rfl⟩
  refine injective_of_short i l t σ σ.injective hi (short_on_orbit j I U hu t hs hS) ?_
  intro f he b hb
  obtain ⟨g,rfl⟩ := (hS b).mp hb
  change (f.map ι).eval t.val = 0 at he
  rw [←hj] at he
  rw [←hn]
  refine move_relations σ.toRingHom ι hi base hc (ρ g) ?_ (j t) f he
  intro a b c hnz he'
  exact (hn g a).trans (congrArg σ (ratio a b c hnz he' g))

end BUFM.FixedField
end

end


-- PDRelation
section



/-! # Transport of a zero divided-power relation, including at two -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable [CharZero E] {A : Subring E} {j : W →+* E}
namespace Admits
variable (J : Admits A j q)

theorem prefix_factor (n : ℕ) (h : q^(n+1) ∣ numerator q f n) :
    ((n+1:ℕ):A) ∣ ∑ i ∈ range (n+1), J.terms f i := by
  obtain ⟨w,hw⟩ := h
  refine ⟨⟨j w * (j q^(n+1) / ((n+1).factorial:E)),mul_mem (J.coef _) (J.gamma _)⟩,?_⟩
  apply (show Function.Injective A.subtype from Subtype.val_injective)
  rw [map_sum,map_mul,map_natCast]
  change (∑ i ∈ range (n+1), term j q f i) = (↑(n+1:ℕ):E) *
    (j w * (j q^(n+1) / ((n+1).factorial:E)))
  have hn : (n.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn' : ((n+1:ℕ):E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply mul_left_cancel₀ hn
  rw [←eval_numerator,hw,map_mul,map_pow,Nat.factorial_succ,Nat.cast_mul]
  rw [Nat.cast_add,Nat.cast_one] at hn'
  field_simp
  ring

theorem kills (hp : 0 < p) (hs : Separated p A) (H : Reflects k q D)
    (hq : k q ∈ D) (h : Expands D k q f 0) {u : A} (hu : Converges p (J.terms f) u) :
    u = 0 := by
  apply hs
  intro d
  obtain ⟨N,hN⟩ := hu d
  let n := p^d * (N+1)
  have hpos : 0 < n := Nat.mul_pos (pow_pos hp _) (Nat.succ_pos _)
  have hge : N ≤ n := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (pow_pos hp _))
  have hd : p^d ∣ n := dvd_mul_right _ _
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hdiv : (p:A)^d ∣ ∑ i ∈ range n, J.terms f i := by
    rw [ha] at hd ⊢
    rw [← Nat.cast_pow]
    exact dvd_trans (Nat.cast_dvd_cast hd) (J.prefix_factor a (H.cleared hq h a))
  have he := dvd_add (hN n hge) hdiv
  rwa [sub_add_cancel] at he


end Admits

end BUFM.Periods.SeriesRing

end
end


-- PDTransport
section


/-! # Substitution into a p-adic divided-power series, independent of its presentation -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {A : Subring E} {j : W →+* E} {J : Admits A j q} {u v : A}

def Transport (p : ℕ) (D : Subring E) (k : W →+* E)
    (J : Admits A j q) (x : E) (u : A) : Prop :=
  ∃ f : ℕ → W, Null p f ∧ Expands D k q f x ∧ Converges p (J.terms f) u

namespace Transport

theorem add (a : Transport p D k J x u) (b : Transport p D k J y v) :
    Transport p D k J (x+y) (u+v) := by
  obtain ⟨f,hf,ef,uf⟩ := a
  obtain ⟨g,hg,eg,ug⟩ := b
  refine ⟨_,?_,ef.add eg,J.add uf ug⟩
  intro d
  obtain ⟨n,hn⟩ := hf d
  obtain ⟨m,hm⟩ := hg d
  exact ⟨max n m,fun i hi ↦ dvd_add (hn _ (le_of_max_le_left hi)) (hm _ (le_of_max_le_right hi))⟩

theorem neg (a : Transport p D k J x u) : Transport p D k J (-x) (-u) := by
  obtain ⟨f,hf,ef,uf⟩ := a
  refine ⟨_,?_,ef.neg,J.neg uf⟩
  intro d
  obtain ⟨n,hn⟩ := hf d
  exact ⟨n,fun i hi ↦ dvd_neg.mpr (hn i hi)⟩

theorem mul [CharZero E] (B : Base k D)
    (a : Transport p D k J x u) (b : Transport p D k J y v) :
    Transport p D k J (x*y) (u*v) := by
  obtain ⟨f,hf,ef,uf⟩ := a
  obtain ⟨g,hg,eg,ug⟩ := b
  exact ⟨_,hf.conv hg,ef.mul eg B.coef B.denom,J.mul hf uf ug⟩

theorem constant (p : ℕ) (B : Base k D) (J : Admits A j q) (a : W) :
    Transport p D k J (k a) ⟨j a,J.coef a⟩ := by
  refine ⟨mon 0 a,mon_null p _ _,?_,?_⟩
  · simpa using mon_expands B q 0 a
  intro d
  refine ⟨1,fun n hn ↦ ?_⟩
  have h : ∑ i ∈ range n, J.terms (mon 0 a) i = (⟨j a,J.coef a⟩ : A) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · apply Subtype.ext
      simp [Admits.terms,term,mon]
    intro i _ hi
    apply Subtype.ext
    simp [Admits.terms,term,mon,hi]
  rw [h,sub_self]
  exact dvd_zero _

theorem unique [CharZero E] (hp : 0 < p) (hs : Separated p A) (H : Reflects k q D)
    (hq : k q ∈ D) (a : Transport p D k J x u) (b : Transport p D k J x v) :
    u = v := by
  have t := a.add b.neg
  rw [add_neg_cancel,←sub_eq_add_neg] at t
  obtain ⟨_,_,e,hh⟩ := t
  exact sub_eq_zero.mp (J.kills hp hs H hq e hh)

end Transport

end BUFM.Periods.SeriesRing

end
end


-- PDSubstitution
section



/-! # Universal substitution for a principal divided-power extension -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {A : Subring E} {j : W →+* E} {J : Admits A j q} {u v : A}

variable [CharZero E]

theorem substitute (hp : 0 < p) (B : Base k D) (hc : Coordinates k q D)
    (ht : Tails p W) (hs : Separated p (ring p q B)) (H : Reflects k q D)
    (J : Admits (ring p q B) j q) :
    ∃ φ : (ring p q B) →+* (ring p q B),
      ∀ a : W, φ ⟨k a,coefficient p B q a⟩ = ⟨j a,J.coef a⟩ := by
  have hu (x : ring p q B) : ∃ y, Transport p D k J x.val y := by
    obtain ⟨f,hf,e⟩ := x.prop
    obtain ⟨y,hy⟩ := J.series (complete_pd B hc ht) hf
    exact ⟨y,f,hf,e,hy⟩
  choose F hF using hu
  have coeff (a : W) : F ⟨k a,coefficient p B q a⟩ = ⟨j a,J.coef a⟩ :=
    Transport.unique hp hs H (B.coef q) (hF _) (Transport.constant p B J a)
  let φ : (ring p q B) →+* (ring p q B) :=
    { toFun := F
      map_one' := by simpa using coeff 1
      map_zero' := by simpa using coeff 0
      map_mul' a b := Transport.unique hp hs H (B.coef q) (hF _) ((hF a).mul B (hF b))
      map_add' a b := Transport.unique hp hs H (B.coef q) (hF _) ((hF a).add (hF b)) }
  exact ⟨φ,coeff⟩


end BUFM.Periods.SeriesRing

end
end


-- PDTilted
section



/-! # Extension of a Frobenius lift across a principal divided-power completion -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable [CharZero E] (B : Base k D)

theorem deformed_power (hp : p.Prime) {a : W} (hq : q = p-a) :
    Scaled (ring p q B) p (k a ^ p) := by
  have h : Scaled (ring p q B) p (k q^p) := by
    simpa using gamma_scaled hp.pos B q (show 0 < 1 by decide)
  have e : Scaled (ring p q B) p ((-k q)^p) := by
    rw [←neg_one_mul (k q),mul_pow]
    exact h.mul_left (pow_mem (neg_mem (one_mem _)) _)
  have hv : Scaled (ring p q B) p (p:E) := ⟨1,one_mem _,(mul_one _).symm⟩
  have hu : k a = (p:E) + -k q := by rw [hq,map_sub,map_natCast]; ring
  rw [hu]
  exact Scaled.add_pow hp (natCast_mem _ _) (neg_mem (coefficient _ B _ _)) (hv.pow hp.pos) e

theorem frobenius_scaled (hp : p.Prime) (σ : W →+* W) {a : W} (hq : q = p-a)
    (ha : σ a = a^p) : Scaled (ring p q B) p ((k.comp σ) q) := by
  obtain ⟨b,hb,e⟩ := deformed_power B hp hq
  refine ⟨1-b,sub_mem (one_mem _) hb,?_⟩
  rw [hq,RingHom.comp_apply,map_sub,map_natCast,ha,map_sub,map_natCast,map_pow,e]
  ring

theorem admitsFrob [hp : Fact p.Prime] (s : ℤ_[p] →+* W)
    (σ : W →+* W) {a : W} (hq : q = p-a) (ha : σ a = a^p) :
    Admits (ring p q B) (k.comp σ) q where
  coef x := coefficient p B q (σ x)
  gamma n := scaled_gamma (frobenius_scaled B hp.out σ hq ha)
    (k.comp s) (fun a ↦ coefficient p B q (s a)) n


end BUFM.Periods.SeriesRing

end
end
