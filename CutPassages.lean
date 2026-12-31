import JoinPassages



/-! # A based circuit with two crossing times -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}
open scoped unitInterval
variable {l r q : B} {U : Set B}
namespace Passage
variable {f : C(F,Over p l)} {g : C(F,Over p r)} {h : C(F,Over p q)}

variable (α : C(I,B)) (K : C(I × F,E)) (hk : ∀ s x, p (K (s,x)) = α s)

def sliceAt (hk : ∀ s x, p (K (s,x)) = α s) (i : I) : C(F,Over p (α i)) where
  toFun x := ⟨K (i,x),hk i x⟩
  continuous_toFun := (K.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

def leg (hk : ∀ s x, p (K (s,x)) = α s) {i j : I} (e : i ≤ j)
    (hi : α i = l) (hj : α j = r)
    (inside : ∀ s ∈ Icc i j, α s ∈ U)
    (left : ∀ x, K (i,x) = (f x).val) (right : ∀ x, K (j,x) = (g x).val) :
    Passage p U f g where
  path := {
    toFun := fun s ↦ α (portion i j e s)
    continuous_toFun := α.continuous.comp (continuous_portion e)
    source' := (congrArg α (portion_zero e)).trans hi
    target' := (congrArg α (portion_one e)).trans hj }
  inside s := inside _ (portion_range e s)
  move := ⟨fun z ↦ K (portion i j e z.1,z.2),
    K.continuous.comp (((continuous_portion e).comp continuous_fst).prodMk continuous_snd)⟩
  above s x := hk _ _
  beginAt x := by
    change K (portion i j e 0,x) = _
    rw [portion_zero]
    exact left _
  endAt x := by
    change K (portion i j e 1,x) = _
    rw [portion_one]
    exact right _

variable {V L R : Set B} {θ : F ≃ₜ Over p b} {j : C(F,F)}

def circuit (hk : ∀ s x, p (K (s,x)) = α s) (i k : I) (e : i ≤ k)
    (a : Passage p U (locate θ) f)
    (hs : α 0 = l) (ht : α 1 = l)
    (start : ∀ x, K (0,x) = (f x).val) (finish : ∀ x, K (1,x) = (f (j x)).val)
    (hl : α i ∈ L) (hr : α k ∈ R)
    (h₁ : ∀ s ∈ Icc 0 i, α s ∈ U) (h₂ : ∀ s ∈ Icc i k, α s ∈ V)
    (h₃ : ∀ s ∈ Icc k 1, α s ∈ U) : Trip p θ U V L R j where
  low := α i
  high := α k
  inLow := hl
  inHigh := hr
  after := sliceAt α K hk i
  before := sliceAt α K hk k
  leave := a.join (leg α K hk (i:=0) (j:=i) i.prop.1 hs rfl h₁ start (fun _ ↦ rfl))
  round := leg α K hk e rfl rfl h₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
  arrive := (leg α K hk (f:=sliceAt α K hk k) (g:= f.comp j) (i:=k) (j:=1)
    k.prop.2 rfl ht h₃ (fun _ ↦ rfl) finish).join (a.back j)

end Passage

end LocalSystem
end BUFM.Singular
end
