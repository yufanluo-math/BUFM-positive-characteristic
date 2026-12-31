import CoreBatch10397
import Packed743.B0037
import CoreBatch10406
import CoreBatch10393
import CoreBatch10448


-- Extended755.E026
section



/-! # Finiteness of the solution space and the de Rham comparison by extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
attribute [local instance] restricted tower
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem finite_solutions [Nontrivial R] [FiniteDimensional K V]
    (S : Submodule k (R ⊗[K] V)) (hb : Function.Bijective (beta S)) :
    FiniteDimensional k S := by
  haveI := Module.Free.of_divisionRing k S
  let b := Module.Free.chooseBasis k S
  let e := LinearEquiv.ofBijective (beta S) hb
  haveI := Module.Finite.finite_basis ((b.baseChange R).map e)
  exact Module.Finite.of_basis b
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
attribute [local instance] restricted tower
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem transported_map (i : R →ₐ[K] D)
    (S : Submodule k (R ⊗[K] V)) (hb : Function.Bijective (beta S)) :
    letI := scalarRing i k
    betaD i (overGround i k) (fun _ ↦ rfl) S =
      (scalarExtension (k:=k) (V:=V) (W:=S) i (LinearEquiv.ofBijective (beta S) hb).symm).symm.toLinearMap := by
  letI := scalarRing i k
  let e := LinearEquiv.ofBijective (beta S) hb
  have ht (y : S) : e (1 ⊗ₜ[k] y) = y.val := by
    change LinearMap.liftBaseChange R S.subtype (1 ⊗ₜ[k] y) = _
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  have h (y : S) : (scalarExtension (k:=k) (V:=V) (W:=S) i e.symm).symm (1 ⊗ₜ[k] y) = push i y.val := by
    apply (scalarExtension (k:=k) (V:=V) (W:=S) i e.symm).injective
    rw [LinearEquiv.apply_symm_apply,scalarExtension_push,← ht y,LinearEquiv.symm_apply_apply]
    simp [push]
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | tmul d y =>
    unfold betaD
    change _ = (scalarExtension (k:=k) (V:=V) (W:=S) i e.symm).symm (d ⊗ₜ[k] y)
    rw [LinearMap.liftBaseChange_tmul,show d ⊗ₜ[k] y = d • (1 ⊗ₜ[k] y) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,h]
    rfl
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Extended755.E027
section





/-! # Filtration on the solution space from one containment in degree zero -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
def multiplicative (Λ : ℤ → Set D) : Prop :=
  ∀ a b x y, x ∈ Λ a → y ∈ Λ b → x * y ∈ Λ (a + b)

theorem smul_period {Λ : ℤ → Set D} (h : multiplicative Λ)
    {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {a b : ℤ} {x : D} {y : D ⊗[K] V}
    (hx : x ∈ Λ a) (hy : y ∈ periodStep l Λ f b) :
    x • y ∈ periodStep l Λ f (a+b) := by
  unfold periodStep at hy ⊢
  simp only [SetLike.mem_coe] at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,d,hd,t,ht,rfl⟩ := hz
    refine Submodule.subset_span ?_
    exact ⟨n,x*d,by rw [add_sub_assoc]; exact h a (b-n) _ _ hx hd,t,ht,mul_smul _ _ _⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add y z _ _ ih jk => rw [smul_add]; exact Submodule.add_mem _ ih jk
  | smul c y _ ih => rw [smul_comm]; exact Submodule.smul_mem _ _ ih
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem from_rational_solutions [Algebra k D] {W : Type u} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {Λ : ℤ → Set D} (h : multiplicative Λ)
    {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    (B : (D ⊗[k] W) →ₗ[D] (D ⊗[K] V))
    (hb : ∀ y, B (1 ⊗ₜ[k] y) ∈ periodStep l Λ f 0)
    {a : ℤ} {x : D ⊗[k] W} (hx : step Λ a x) :
    B x ∈ periodStep l Λ f a := by
  refine Symbols.on_step (P:=fun t ↦ B t ∈ periodStep l Λ f a) hx ?_ ?_ ?_
  · change B 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c hc y
    rw [show c ⊗ₜ[k] y = c • (1 ⊗ₜ[k] y) by rw [smul_tmul',smul_eq_mul,mul_one],map_smul]
    simpa only [add_zero] using smul_period h hc (hb y)
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
def shiftsToZero (Λ : ℤ → Set D) : Prop :=
  ∀ a, ∃ c ∈ Λ (-a), ∀ z, c*z ∈ Λ 0 → z ∈ Λ a

theorem from_step_zero [Algebra k D] {W : Type u} [AddCommGroup W] [Module k W]
    {Λ : ℤ → Set D} (h : multiplicative Λ) (ht : shiftsToZero Λ)
    {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    (B : (D ⊗[k] W) →ₗ[D] (D ⊗[K] V))
    (hb : ∀ x, B x ∈ periodStep l Λ f 0 → step Λ 0 x)
    (a : ℤ) (x : D ⊗[k] W) (hx : B x ∈ periodStep l Λ f a) : step Λ a x := by
  obtain ⟨c,hc,he⟩ := ht a
  have h₁ : B (c • x) ∈ periodStep l Λ f 0 := by
    rw [map_smul]
    simpa only [neg_add_cancel] using smul_period h hc hx
  intro t
  apply he
  simpa only [map_smul,smul_eq_mul] using hb _ h₁ t
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Extended755.E028
section




/-! # Crystalline admissibility tested at the zeroth filtration step -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
attribute [local instance] restricted tower
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
def atZero (k : Type v) [Field k] [Algebra k R] (T : (R ⊗[K] V) → (R ⊗[K] V))
    (i : R →ₐ[K] D) (l : L →ₐ[K] D) (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  letI := scalarRing i k
  ∃ S : Submodule k (R ⊗[K] V), realizes T i (periodStep l Λ f) S ∧
    Function.Bijective (beta S) ∧ ∀ x,
      betaD i (overGround i k) (fun _ ↦ rfl) S x ∈ periodStep l Λ f 0 → step Λ 0 x

theorem atZero_iff [Nontrivial R] [FiniteDimensional K V]
    {T : (R ⊗[K] V) → (R ⊗[K] V)}
    {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D} {f : ℤ → Submodule L (L ⊗[K] V)}
    (h : multiplicative Λ) (ht : shiftsToZero Λ) :
    letI := scalarRing i k
    atZero k T i l Λ f ↔ admissible T i (overGround i k) (fun _ ↦ rfl) Λ (periodStep l Λ f) := by
  letI := scalarRing i k
  constructor
  · rintro ⟨S,hS,hb,hf⟩
    haveI := finite_solutions S hb
    refine ⟨S,hS,this,hb,?_,fun a x ↦ ⟨from_step_zero (k:=k) (W:=S) (l:=l) (f:=f) h ht
        (betaD i (overGround i k) (fun _ ↦ rfl) S) hf a x,?_⟩⟩
    · rw [transported_map i S hb]
      exact LinearEquiv.bijective _
    · intro hx
      refine from_rational_solutions (k:=k) (W:=S) (l:=l) (f:=f) h
        (betaD i (overGround i k) (fun _ ↦ rfl) S) ?_ hx
      intro y
      unfold betaD
      rw [LinearMap.liftBaseChange_tmul,one_smul]
      exact ((hS _).mp y.property).2
  · rintro ⟨S,hS,_,hb,_,hf⟩
    exact ⟨S,hS,hb,fun x ↦ (hf 0 x).mp⟩
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

def criterionAtZero (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      Iff (numerical v ψ f ⊤) (Canonical.atZero k T i l Λ f)

theorem criterionAtZero.full [Nontrivial R]
    {φ : R →ₐ[k] R} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (h : criterionAtZero φ i l Λ σ v)
    (h₁ : Canonical.multiplicative Λ) (h₂ : Canonical.shiftsToZero Λ) :
    theoremFor Iff φ i l Λ σ v := by
  intro V av m d ψ f hi ha hm hf hu hl T hT ht
  exact (h V ψ f hi ha hm hf hu hl T hT ht).trans
    (Canonical.atZero_iff h₁ h₂)
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Extended755.E030
section


/-! # The scalar fundamental exact sequence and the lattice of rational solutions -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem semilinear_on_periods {T : (R ⊗[K] V) → (R ⊗[K] V)}
    {φ : R →ₐ[k] R} {ψ : V → V}
    (ha : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)
    (a : R) (x : R ⊗[K] V) : T (a • x) = φ a • T x := by
  have h₀ : T 0 = 0 := by
    have h := he 0 0
    rwa [zero_tmul,map_zero,zero_tmul] at h
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,h₀,smul_zero]
  | add x y hx hy => rw [smul_add,ha,ha,hx,hy,smul_add]
  | tmul c x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,he,map_mul,he,TensorProduct.smul_tmul',smul_eq_mul]

def scalarSurjection (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (Λ : ℤ → Set D) : Prop :=
  ∀ a : D, ∃ r : R, φ r = r ∧ a - i r ∈ Λ 0
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem split_by_fixed_tensors [Algebra k D] {W : Type u} [AddCommGroup W] [Module k W]
    {Λ : ℤ → Set D} {φ : R →ₐ[k] R} {i : R →ₐ[K] D} {T : (R ⊗[K] V) → (R ⊗[K] V)}
    (O : Subalgebra k D) (hO : Λ 0 = (O : Set D))
    (hp : scalarSurjection φ i Λ) (ha : ∀ x y, T (x+y) = T x + T y)
    (hc : ∀ r x, T (r • x) = φ r • T x)
    (s : W → R ⊗[K] V) (hs : ∀ y, T (s y) = s y)
    (B : (D ⊗[k] W) →ₗ[D] (D ⊗[K] V))
    (hb : ∀ a y, B (a ⊗ₜ[k] y) = a • push i (s y)) (x : D ⊗[k] W) :
    ∃ (u : D ⊗[k] W) (z : R ⊗[K] V),
      step Λ 0 u ∧ T z = z ∧ B x = B u + push i z := by
  induction x using TensorProduct.induction_on with
  | zero =>
    refine ⟨0,0,fun f ↦ ?_,?_,?_⟩
    · rw [map_zero,hO]
      exact O.zero_mem
    · simpa using (hc 0 0)
    · simp [push]
  | add x y hx hy =>
    obtain ⟨u,z,hu,hz,he⟩ := hx
    obtain ⟨v,w,hv,hw,hf⟩ := hy
    refine ⟨u+v,z+w,fun f ↦ ?_,by rw [ha,hz,hw],?_⟩
    · rw [map_add,hO]
      exact O.add_mem (by rw [← SetLike.mem_coe,hO.symm]; exact hu f)
        (by rw [← SetLike.mem_coe,hO.symm]; exact hv f)
    · rw [map_add,he,hf,map_add,add_add_add_comm]
      simp only [push,map_add]
  | tmul a y =>
    obtain ⟨r,hr,h₀⟩ := hp a
    refine ⟨(a-i r) ⊗ₜ[k] y,r • s y,fun f ↦ ?_,by rw [hc,hr,hs],?_⟩
    · rw [component_tmul,hO]
      rw [hO] at h₀
      exact O.mul_mem (O.algebraMap_mem _) h₀
    · rw [hb,hb,push_smul,← _root_.add_smul,sub_add_cancel]
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
theorem integral_of_comparison [Algebra k D]
    {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {Λ : ℤ → Set D} {φ : R →ₐ[k] R} {i : R →ₐ[K] D} {T : (R ⊗[K] V) → (R ⊗[K] V)}
    {l : L →ₐ[K] D} {f : ℤ → Submodule L (L ⊗[K] V)}
    (O : Subalgebra k D) (hO : Λ 0 = (O : Set D)) (hm : multiplicative Λ)
    (hp : scalarSurjection φ i Λ) (ha : ∀ x y, T (x+y) = T x + T y)
    (hc : ∀ r x, T (r • x) = φ r • T x)
    (s : W → R ⊗[K] V)
    (hs : ∀ y, T (s y) = s y ∧ push i (s y) ∈ periodStep l Λ f 0)
    (hw : ∀ z, T z = z → push i z ∈ periodStep l Λ f 0 → ∃ y, s y = z)
    (B : (D ⊗[k] W) →ₗ[D] (D ⊗[K] V)) (hi : Function.Injective B)
    (hb : ∀ a y, B (a ⊗ₜ[k] y) = a • push i (s y))
    (x : D ⊗[k] W) (hx : B x ∈ periodStep l Λ f 0) : step Λ 0 x := by
  obtain ⟨u,z,hu,hz,he⟩ := split_by_fixed_tensors O hO hp ha hc s (fun y ↦ (hs y).1) B hb x
  have hB (y) : B (1 ⊗ₜ[k] y) ∈ periodStep l Λ f 0 := by
    rw [hb,one_smul]
    exact (hs y).2
  have huv := from_rational_solutions hm B hB hu
  have h₀ : push i z ∈ periodStep l Λ f 0 := by
    rw [← add_sub_cancel_left (B u) (push i z),← he]
    exact Submodule.sub_mem _ hx huv
  obtain ⟨y,rfl⟩ := hw z hz h₀
  have ex : x = u + 1 ⊗ₜ[k] y := by
    apply hi
    rw [map_add,hb,one_smul,he]
  intro h
  rw [ex,map_add,component_tmul,mul_one,hO]
  apply O.add_mem _ (O.algebraMap_mem _)
  rw [← SetLike.mem_coe,← hO]
  exact hu h
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Extended755.E031
section



/-! # The natural comparison and the exact sequence imply filtered admissibility -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Canonical
attribute [local instance] restricted tower
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]
def comparisonIso (k : Type v) [Field k] [Algebra k R]
    (T : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D)
    (l : L →ₐ[K] D) (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  ∃ S : Submodule k (R ⊗[K] V), realizes T i (periodStep l Λ f) S ∧ Function.Bijective (beta S)

theorem atZero_of_comparison [Nontrivial R] [FiniteDimensional K V]
    {T : (R ⊗[K] V) → (R ⊗[K] V)} {φ : R →ₐ[k] R} {ψ : V → V}
    {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D} {f : ℤ → Submodule L (L ⊗[K] V)}
    (hO : letI := scalarRing i k; ∃ O : Subalgebra k D, Λ 0 = (O : Set D))
    (hm : multiplicative Λ) (hp : scalarSurjection φ i Λ)
    (ha : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) :
    comparisonIso k T i l Λ f ↔ atZero k T i l Λ f := by
  letI := scalarRing i k
  constructor
  · rintro ⟨S,hS,hb⟩
    obtain ⟨O,hO⟩ := hO
    haveI := finite_solutions S hb
    let B := betaD i (overGround i k) (fun _ ↦ rfl) S
    have hi : Function.Injective B := by
      unfold B
      rw [transported_map i S hb]
      exact LinearEquiv.injective _
    refine ⟨S,hS,hb,integral_of_comparison (l:=l) (f:=f) O hO hm hp ha
      (semilinear_on_periods ha he) (fun y : S ↦ y.val) (fun y ↦ (hS _).mp y.property)
      ?_ B hi ?_⟩
    · exact fun z hz h₀ ↦ ⟨⟨z,(hS z).mpr ⟨hz,h₀⟩⟩,rfl⟩
    · intro a y
      unfold B betaD
      rw [LinearMap.liftBaseChange_tmul]
      rfl
  · rintro ⟨S,hS,hb,_⟩
    exact ⟨S,hS,hb⟩
end Canonical
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral

def criterionByComparison (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      Iff (numerical v ψ f ⊤) (Canonical.comparisonIso k T i l Λ f)

theorem criterionByComparison.at_zero [Nontrivial R]
    {φ : R →ₐ[k] R} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (h : criterionByComparison φ i l Λ σ v)
    (hO : letI := scalarRing i k; ∃ O : Subalgebra k D, Λ 0 = (O : Set D))
    (hm : Canonical.multiplicative Λ) (hp : Canonical.scalarSurjection φ i Λ) :
    criterionAtZero φ i l Λ σ v := by
  intro V av m d ψ f hi ha hv hf hu hl T hT ht
  exact (h V ψ f hi ha hv hf hu hl T hT ht).trans
    (Canonical.atZero_of_comparison (l:=l) (f:=f) hO hm hp hT ht)
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
