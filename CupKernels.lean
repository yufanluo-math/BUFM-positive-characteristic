import CoreBatch00569



/-! # Detecting both kernels of the compactly supported cup products -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace CompactSecond.FiniteRing
open CompactFirst
open scoped Classical
namespace Detection

variable {X Y Z α β : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def Both (a : α → X) (b : β → Y) (v : α → β → Z) : Prop :=
  (∀ x, (∀ y, v x y = 0) → a x = 0) ∧ (∀ y, (∀ x, v x y = 0) → b y = 0)

private theorem finiteCharacters (X : Type u) [AddCommGroup X] [Finite X] :
    Finite (X →+ CompactSupport.Circle) := by
  obtain ⟨g,hg⟩ := circle_bound (AlgebraicClosure ℚ) X
  exact Finite.of_injective g hg

theorem perfect [Finite Y] (f : X →+ Y →+ CompactSupport.Circle)
    {a : α → X} {b : β → Y} {v : α → β → Z}
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (e : ∀ x y, f (a x) (b y) = 0 ↔ v x y = 0) (h : Both a b v) :
    Finite X ∧ Function.Bijective f := by
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := ha x
    exact h.1 x fun y ↦ (e x y).mp (by rw [hx]; rfl)
  have ht : Function.Injective (transpose f) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨y,rfl⟩ := hb y
    exact h.2 y fun x ↦ (e x y).mp (DFunLike.congr_fun hy (a x))
  haveI := finiteCharacters Y
  haveI := Finite.of_injective f hf
  haveI := finiteCharacters X
  refine ⟨inferInstance,(Nat.bijective_iff_injective_and_card _).mpr ⟨hf,?_⟩⟩
  have he := Nat.card_le_card_of_injective _ ht
  rw [dual_order] at he
  exact le_antisymm (Nat.card_le_card_of_injective _ hf) ((dual_order Y).le.trans he)

variable {p b : ℕ} [Fact p.Prime]

def identify (h : ∀ y : Y, p^b • y = 0) :
    (Y →+ ZMod (p^b)) ≃+ (Y →+ CompactSupport.Circle) :=
  AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun f : Y →+ ZMod (p^b) ↦ (fraction (p^b)).comp f)
    (fun f g ↦ AddMonoidHom.ext fun y ↦ map_add (fraction (p^b)) (f y) (g y))) (by
    constructor
    · intro f g e
      exact AddMonoidHom.ext fun y ↦ fraction_injective _ (DFunLike.congr_fun e y)
    intro f
    obtain ⟨g,hg⟩ := (forget_bijective h).2 f
    refine ⟨(residue p b).symm.toAddMonoidHom.comp g,?_⟩
    rw [← hg]
    exact AddMonoidHom.ext fun y ↦ congrArg (fun x : Target p b ↦ x.val)
      ((residue p b).apply_symm_apply (g y)))

theorem identify_value (h : ∀ y : Y, p^b • y = 0) (f : Y →+ CompactSupport.Circle) (y : Y) :
    fraction (p^b) ((identify h).symm f y) = f y :=
  DFunLike.congr_fun ((identify h).apply_symm_apply f) y

end Detection
end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
