import Positive.PlusSpan
import CoreBatch00732
import CoreBatch10261
import CoreBatch00285
import CoreBatch00742
import CoreBatch10269
import CoreBatch00743
import CoreBatch00737
import CoreBatch00303
import BUFM.DiscriminantChange
import CoreBatch10254
import CoreBatch10257


-- Positive.SimpleTransfer
section




/-! # Detecting simplicity after a change of coefficient embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

abbrev byMap (f : O →+* k) (s : G →* GL ι O) :=
  (GeneralLinearGroup.map f).comp s

theorem full_over [IsAlgClosed k] (A : Arithmetic.{u}) (f : O →+* k)
    (h : Simple (byMap f s).range) :
    Dual.Denominator (fun _ _ : ι ↦ True) (f.mapMatrix ∘ fun x ↦ (s x).val) 1 := by
  intro X hX
  clear hX
  rw [one_smul]
  obtain ⟨a,rfl⟩ := h.full A.fields.endDensity X
  induction a using MonoidAlgebra.induction_on with
  | hM x =>
    rw [Patch.mat,MonoidAlgebra.lift_of]
    exact Submodule.subset_span ⟨x,rfl⟩
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul b x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem across_fields [IsAlgClosed k] (A : Arithmetic.{u}) (f : O →+* k) (i : O →+* E)
    (hi : Function.Injective i) (h : Simple (byMap f s).range) :
    Simple (byMap i s).range := by
  classical
  let P := fun _ _ : ι ↦ True
  letI : Fintype (Cells P) := Fintype.ofFinite _
  let u := fun g ↦ (s g).val
  have hu : ∀ g, On P (u g) := fun _ _ _ hn ↦ False.elim (hn trivial)
  obtain ⟨b,hb⟩ := (span_iff_minor u f hu).mp (full_over A f h)
  refine simple_span (P := P) (fun _ _ ↦ trivial) (one_ne_zero : (1 : E) ≠ 0)
    ((span_iff_minor u i hu).mpr ⟨b,?_⟩)
  exact fun he ↦ hb (by rw [hi (he.trans (map_zero i).symm),map_zero])

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TwistedSimplicity
section


/-! # The centred representation stays absolutely irreducible over every extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

theorem scalar_change (f : O →+* k) (θ : G →* Oˣ) (h : Simple (byMap f s).range) :
    Simple (byMap f (Dwork.Correction.twist s θ)).range := by
  intro W hw
  apply h
  rintro _ ⟨g,rfl⟩ x hx
  have hm := hw _ ⟨g,rfl⟩ x hx
  have he : (byMap f (Dwork.Correction.twist s θ) g).val =
      f (θ g).val • (byMap f s g).val := by
    ext i j
    exact map_mul f _ _
  rw [SingleBlock.act,he,smul_mulVec_assoc] at hm
  rw [SingleBlock.act]
  exact (W.smul_mem_iff (((θ g).isUnit.map f).ne_zero)).mp hm

variable [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [Nonempty ι]
    {r : GK L →* GL ι O}

theorem after_change (A : Arithmetic.{u}) (h : SteinbergModel p r) (Q : FieldView L K)
    (θ : GK L →* Oˣ) (i : O →+* E) (hi : Function.Injective i) :
    Simple (byMap i ((Dwork.Correction.twist r θ).comp Q.emb)).range := by
  obtain ⟨k,_,_,_,f,T,ht,⟨Z⟩,he⟩ := h.realize
  obtain ⟨hr,⟨V⟩⟩ := Z.same A.fields.endDensity ht (s := byMap f r) he
  haveI := Q.finite
  haveI : Q.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  have ha : Simple (byMap f (r.comp Q.emb)).range := by
    change Simple ((byMap f r).comp Q.emb).range
    rw [MonoidHom.range_comp]
    exact (V.restrict hr Q.emb.range).mono (Subgroup.map_mono inf_le_right)
  have hc : (Dwork.Correction.twist r θ).comp Q.emb =
      Dwork.Correction.twist (r.comp Q.emb) (θ.comp Q.emb) := MonoidHom.ext fun _ ↦ rfl
  rw [hc]
  exact scalar_change i (θ.comp Q.emb) (s := r.comp Q.emb)
    (across_fields A f i (s := r.comp Q.emb) hi ha)

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TraceCosets
section


/-! # An irreducible restriction prevents vanishing of the trace on a whole coset -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

variable {H : Type u} [Group H] [Nonempty ι]

theorem coset_nonzero [IsAlgClosed k] [CharZero k] (A : Arithmetic.{u}) (f : O →+* k)
    (j : H →* G) (h : Simple (byMap f (s.comp j)).range) (g : G) :
    ∃ x, (s (j x * g)).val.trace ≠ 0 := by
  by_contra! he
  let r := byMap f (s.comp j)
  let T := byMap f s g
  have hn (a : MonoidAlgebra k H) : (Patch.mat (values r) a * T.val).trace = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | hM x =>
      rw [Patch.mat,MonoidAlgebra.lift_of]
      have hx := congrArg f (he x)
      rw [map_zero,map_mul,Units.val_mul,AddMonoidHom.map_trace] at hx
      change (f.mapMatrix (s (j x)).val * f.mapMatrix (s g).val).trace = 0
      rw [← map_mul]
      exact hx
    | hadd x y hx hy => rw [map_add,add_mul,trace_add,hx,hy,add_zero]
    | hsmul b x hx => rw [map_smul,smul_mul_assoc,trace_smul,hx,smul_zero]
  obtain ⟨a,ha⟩ := h.full A.fields.endDensity T.inv
  have hf := hn a
  change Patch.mat (values r) a = T.inv at ha
  rw [ha,T.inv_val,trace_one] at hf
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hf

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TraceOffKernel
section



/-! # Geometric Frobenius with nonzero trace outside the character kernel -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open Avoidance 
variable {p : ℕ} [Fact p.Prime] [IsDomain O] [IsDiscreteValuationRing O]
    {r : GK K →* GL ι O} {C : Type u} [CommGroup C] {χ : GK K →* C} {S : Set (Place K)}

theorem detect_trace (A : Arithmetic.{u}) (hc : IsLocallyConstant χ)
    (hr : ∀ n, IsLocallyConstant (modLevel r n)) (hS : S.Finite) (g : GK K)
    (he : (r g).val.trace ≠ 0) :
    ∃ z : Frobenius K, z.v ∉ S ∧ χ z.φ⁻¹ = χ g ∧ (r z.φ⁻¹).val.trace ≠ 0 := by
  obtain ⟨n,_,hn⟩ := deep_of_ne_zero he
  have hd := hc.prodMk (hr n)
  obtain ⟨z,hz,h⟩ := Chebotarev.geometric (A.fields.split K) hS
    (hd.isOpen_fiber (χ g,modLevel r n g)) ⟨g,rfl⟩
  have hv : modLevel r n z.φ⁻¹ = modLevel r n g := congrArg Prod.snd h
  refine ⟨z,hz,congrArg Prod.fst h,(hn.transport ?_ he).1⟩
  rw [← Ideal.Quotient.eq,AddMonoidHom.map_trace,AddMonoidHom.map_trace]
  exact congrArg Matrix.trace hv

theorem detects_twist (A : Arithmetic.{u}) (hc : IsLocallyConstant χ)
    (hr : ∀ n, IsLocallyConstant (modLevel r n)) (hS : S.Finite)
    (θ : GK K →* Oˣ) (g : GK K) (hg : χ g ≠ 1) (he : (r g).val.trace ≠ 0) :
    ∃ z : Frobenius K, z.v ∉ S ∧ χ z.φ⁻¹ ≠ 1 ∧
      (Dwork.Correction.twist r θ z.φ⁻¹).val.trace ≠ 0 := by
  obtain ⟨z,hz,hx,ht⟩ := detect_trace A hc hr hS g he
  refine ⟨z,hz,hx.trans_ne hg,?_⟩
  change ((θ z.φ⁻¹).val • (r z.φ⁻¹).val).trace ≠ 0
  rw [trace_smul,smul_eq_mul]
  exact mul_ne_zero (θ z.φ⁻¹).ne_zero ht

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NoTwistOnTower
section


/-! # Exclusion of the self-twist obstruction at every cyclic step -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open Avoidance
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {N : Type u} [Field N] [NumberField N] [Algebra N L] [Algebra N K] [IsScalarTower N L K]
    {r : GK N →* GL ι V.D} {Z : FieldView N L} {Z' : FieldView N K} {Y : FieldView L K}
    {κ : ℤ_[p] →+* V.D} {θ : GK N →* V.Dˣ}

/-- Consequence on good local factors of invariance under a nontrivial
character of the cyclic Galois group. -/
def Vanishing (Y : FieldView L K) (s : GK L →* GL ι O) : Prop :=
  ∃ (C : Type u) (_ : CommGroup C) (χ : GK L →* C),
    χ ≠ 1 ∧ Y.emb.range ≤ χ.ker ∧ ∃ S : Set (Place L), S.Finite ∧
      ∀ z : Frobenius L, z.v ∉ S → χ z.φ⁻¹ ≠ 1 → (s z.φ⁻¹).val.trace = 0

omit [Algebra N K] [IsScalarTower N L K] [CharZero V.D] in
theorem no_self_twist [Nonempty ι] (A : Arithmetic.{u}) (h : SteinbergModel p r)
    (Z : FieldView N L) (Y : FieldView L K) (θ : GK N →* V.Dˣ) :
    ¬ Vanishing Y ((Dwork.Correction.twist r θ).comp Z.emb) := by
  rintro ⟨C,_,χ,hn,hl,S,hS,hv⟩
  obtain ⟨g,hg⟩ := DFunLike.ne_iff.mp hn
  haveI := top_group (K := L)
  have hc := Marked.lc_of_open (a := χ) (Subgroup.isOpen_mono hl Y.opened)
  obtain ⟨k,_,_,_,f,T,ht,⟨D⟩,he⟩ := h.realize
  obtain ⟨hr,⟨U⟩⟩ := D.same A.fields.endDensity ht (s := byMap f r) he
  let e := Z.emb.comp Y.emb
  haveI := compact_galois (K := N)
  haveI := top_group (K := N)
  have ho : IsOpen (e.range : Set (GK N)) := by
    unfold e
    rw [MonoidHom.range_comp]
    exact Z.open_embedding.isOpenMap _ Y.opened
  haveI := Subgroup.quotient_finite_of_isOpen e.range ho
  haveI : e.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  have ha : Simple (byMap f ((r.comp Z.emb).comp Y.emb)).range := by
    change Simple ((byMap f r).comp e).range
    rw [MonoidHom.range_comp]
    exact (U.restrict hr e.range).mono (Subgroup.map_mono inf_le_right)
  obtain ⟨x,hx⟩ := coset_nonzero A f (s := r.comp Z.emb) Y.emb ha g
  have hlc (n) : IsLocallyConstant (modLevel (r.comp Z.emb) n) :=
    (h.reductions n).comp_continuous Z.continuous
  have hy : χ (Y.emb x * g) ≠ 1 := by
    rw [map_mul,MonoidHom.mem_ker.mp (hl ⟨x,rfl⟩),one_mul]
    exact hg
  obtain ⟨z,hz,hq,hd⟩ := detects_twist A hc hlc hS (θ.comp Z.emb) _ hy hx
  exact hd (hv _ hz hq)

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PrimeChange
section




/-! # The cyclic base change input and its iteration on the centred spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open Avoidance
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {N : Type u} [Field N] [NumberField N] [Algebra N L] [Algebra N K] [IsScalarTower N L K]
    {r : GK N →* GL ι V.D} {Z : FieldView N L} {Z' : FieldView N K} {Y : FieldView L K}
    {κ : ℤ_[p] →+* V.D} {θ : GK N →* V.Dˣ}

open CyclicTower

/-- Prime cyclic base change (including transport in degree one) in
the conjugate self-dual weight zero spectrum. In the noncuspidal
alternative retain only the trace consequence of the self-twist.
The hypothesis includes compatibility of the attached representations
with the local base changes away from a finite set. -/
def Spectra.primeChange (A₀ : Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L N A K : Type u} [Field L] [NumberField L]
    [Field N] [NumberField N] [Algebra L N] [Field A] [NumberField A]
    [Field K] [NumberField K] [Algebra A K] [Algebra N K] [IsGalois N K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    (Q : FieldView L N) (W : FieldView A K) (Z : FieldView N K)
    (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D),
      CM Q → CM W → (finrank N K = 1 ∨ (finrank N K).Prime) →
      A₀.selfDual.models.realizes Q κ r →
      A₀.selfDual.models.realizes W κ (r.comp Z.emb) ∨ Vanishing Z r

variable {A₀ : Spectra.{u}}

def on_tower (A₀ : Spectra.{u}) (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D) : Property N :=
  fun Q Z ↦ A₀.selfDual.models.realizes Q κ (r.comp Z.emb)

theorem transfer_rule [Nonempty ι] (A : Arithmetic.{u}) (ac : A₀.primeChange)
    (h : SteinbergModel p r) (θ : GK N →* V.Dˣ) (κ : ℤ_[p] →+* V.D) :
    Transfer (on_tower A₀ κ (Dwork.Correction.twist r θ)) := by
  intro L M A' K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Z W Z' Y hc hc' hd hy ha
  let ht := Dwork.Correction.twist r θ
  have hh := (ac Q W Y κ (ht.comp Z.emb) hc hc' hd ha).resolve_right (no_self_twist A h Z Y θ)
  have he : (ht.comp Z.emb).comp Y.emb = ht.comp Z'.emb := by
    ext1 g
    exact congrArg ht (hy g)
  rw [he] at hh
  exact hh

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SolubleChange
section


/-! # The final conjugate self-dual cuspidal spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] 
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open CyclicTower Completions
variable {p : ℕ} [Fact p.Prime] {D : Curves.Valuation.{u} p} [CharZero D.D]
    {N M : Type u} [Field N] [NumberField N] [Field M] [NumberField M]
    [Algebra L N] [Algebra L M] [Algebra M K] [Algebra N K]
    {r : GK N →* GL ι D.D} {Z : FieldView N K} {Q : FieldView L N}
    {R : FieldView L M} {V : FieldView M K} {A₀ : Spectra.{u}}
    {κ : ℤ_[p] →+* D.D} {θ : GK N →* D.Dˣ}

theorem soluble_change [Nonempty ι] (A : Arithmetic.{u}) (ac : A₀.primeChange)
    (h : SteinbergModel p r) (hc : CM Q) (hc' : CM V) (t : TwoSteps R)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g))
    (ha : A₀.selfDual.models.realizes Q κ (Dwork.Correction.twist r θ)) :
    A₀.selfDual.models.realizes V κ ((Dwork.Correction.twist r θ).comp Z.emb) := by
  refine transfer (transfer_rule A ac h θ κ) hc hc' ?_ t he
  let f := Dwork.Correction.twist r θ
  have hf : f.comp (FieldView.identity N).emb = f :=
    MonoidHom.ext fun g ↦ congrArg f (FieldView.id_point g)
  change A₀.selfDual.models.realizes Q κ (f.comp (FieldView.identity N).emb)
  rwa [hf]

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeilSpectrum
section



/-! # Weight-zero cuspidal realizations with their local inertia parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open CyclicTower
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L K} {r : GK K →* GL ι V.D}
    {T : WeilInertia K (Fintype.card ι)} {A₀ : Spectra.{u}}

/-- A refinement of the cuspidal spectrum on the linear group. The last
argument is the family of finite Weil inertia actions. -/
structure WeilSpectrum (A₀ : Spectra.{u}) where
  occurs : ∀ {p : ℕ} [Fact p.Prime] {L K : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D], FieldView L K →
    (ℤ_[p] →+* V.D) → (GK K →* GL ι V.D) → WeilInertia K (Fintype.card ι) → Prop

namespace WeilSpectrum
variable (D : WeilSpectrum A₀)

/-- Remember the local parameters of an attached cuspidal representation. -/
def lift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L K : Type u} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    (Q : FieldView L K) (κ : ℤ_[p] →+* V.D) (r : GK K →* GL ι V.D),
    CM Q → A₀.selfDual.models.realizes Q κ r → ∃ T, D.occurs Q κ r T

/-- Under strong cyclic base change, a trivial action of an inertia
element remains trivial upon restriction. The other alternative is
vanishing of traces from a nontrivial self-twist. -/
def cyclic : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L N A K : Type u} [Field L] [NumberField L]
    [Field N] [NumberField N] [Algebra L N] [Field A] [NumberField A]
    [Field K] [NumberField K] [Algebra A K] [Algebra N K] [IsGalois N K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    (Q : FieldView L N) (W : FieldView A K) (Z : FieldView N K)
    (κ : ℤ_[p] →+* V.D) (r : GK N →* GL ι V.D) (T : WeilInertia N (Fintype.card ι)),
      CM Q → CM W → (finrank N K = 1 ∨ (finrank N K).Prime) →
      D.occurs Q κ r T →
      (∃ T', D.occurs W κ (r.comp Z.emb) T' ∧ ∀ g, T.clean (Z.emb g) → T'.clean g) ∨
        Vanishing Z r

end WeilSpectrum

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeilTower
section


/-! # Propagation of trivial inertia along the actual subnormal tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] 
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open CyclicTower Completions
variable {p : ℕ} [Fact p.Prime] {D : Curves.Valuation.{u} p} [CharZero D.D]
    {N M : Type u} [Field N] [NumberField N] [Field M] [NumberField M]
    [Algebra L N] [Algebra L M] [Algebra M K] [Algebra N K]
    {r : GK N →* GL ι D.D} {Z : FieldView N K} {Q : FieldView L N}
    {R : FieldView L M} {V : FieldView M K} {A₀ : Spectra.{u}}
    {κ : ℤ_[p] →+* D.D} {θ : GK N →* D.Dˣ}


namespace WeilSpectrum
variable (Y : WeilSpectrum A₀) {T : WeilInertia N (Fintype.card ι)}

def above (Y : WeilSpectrum A₀) (κ : ℤ_[p] →+* D.D) (r : GK N →* GL ι D.D)
    (T : WeilInertia N (Fintype.card ι)) : Property N :=
  fun Q Z ↦ ∃ T', Y.occurs Q κ (r.comp Z.emb) T' ∧ ∀ g, T.clean (Z.emb g) → T'.clean g

theorem step [Nonempty ι] (A : Arithmetic.{u}) (ac : Y.cyclic) (h : SteinbergModel p r)
    (κ : ℤ_[p] →+* D.D) (θ : GK N →* D.Dˣ) (T : WeilInertia N (Fintype.card ι)) :
    Transfer (Y.above κ (Dwork.Correction.twist r θ) T) := by
  intro L M A' K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Z W Z' Z₁ hc hc' hd hy ha
  obtain ⟨T₁,ht,hT⟩ := ha
  let f := Dwork.Correction.twist r θ
  obtain ⟨T₂,h₂,hT₂⟩ := (ac Q W Z₁ κ (f.comp Z.emb) T₁ hc hc' hd ht).resolve_right
    (no_self_twist A h Z Z₁ θ)
  have he : (f.comp Z.emb).comp Z₁.emb = f.comp Z'.emb := by
    ext1 g
    exact congrArg f (hy g)
  rw [he] at h₂
  exact ⟨T₂,h₂,fun g hg ↦ hT₂ g (hT _ (by rw [hy];exact hg))⟩

theorem soluble [Nonempty ι] (A : Arithmetic.{u}) (ac : Y.cyclic) (h : SteinbergModel p r)
    (hc : CM Q) (hc' : CM V) (t : TwoSteps R)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g))
    (ha : Y.occurs Q κ (Dwork.Correction.twist r θ) T) :
    Y.above κ (Dwork.Correction.twist r θ) T V Z := by
  refine transfer (Y.step A ac h κ θ T) hc hc' ?_ t he
  let f := Dwork.Correction.twist r θ
  have hf : f.comp (FieldView.identity N).emb = f :=
    MonoidHom.ext fun g ↦ congrArg f (FieldView.id_point g)
  refine ⟨T,?_,fun g hg ↦ ?_⟩
  · change Y.occurs Q κ (f.comp (FieldView.identity N).emb) T
    rwa [hf]
  rwa [FieldView.id_point] at hg

end WeilSpectrum

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CleanPlaces
section



/-! # Triviality of Weil inertia at each place of the prescribed set -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] 
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

open CyclicTower Completions
variable {p : ℕ} [Fact p.Prime] {D : Curves.Valuation.{u} p} [CharZero D.D]
    {N M : Type u} [Field N] [NumberField N] [Field M] [NumberField M]
    [Algebra L N] [Algebra L M] [Algebra M K] [Algebra N K]
    {r : GK N →* GL ι D.D} {Z : FieldView N K} {Q : FieldView L N}
    {R : FieldView L M} {V : FieldView M K} {A₀ : Spectra.{u}}
    {κ : ℤ_[p] →+* D.D} {θ : GK N →* D.Dˣ}


namespace WeilSpectrum
variable (Y : WeilSpectrum A₀) {T : WeilInertia N (Fintype.card ι)}

def TrivialAt (T : WeilInertia K (Fintype.card ι)) (V : FieldView M K) (v : Place M) : Prop :=
  ∀ l, Above l v → ∀ x : GK K, InertiaAt l (V.emb x) → T.clean x

omit [NumberField M] [NumberField L] [NumberField K] [NumberField N] [LinearOrder ι] in
theorem trivial_at {U : OpenNormalSubgroup (GK L)} {H : OpenNormalSubgroup (GK N)}
    {d : Set ℕ} (ht : ∀ g ∈ H.toSubgroup, T.clean g)
    (hu : ∀ x, Q.emb x ∈ U.toSubgroup → x ∈ H.toSubgroup)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g)) (hs : CutAt.LocallySplit R U d)
    {T' : WeilInertia K (Fintype.card ι)} (hT : ∀ g, T.clean (Z.emb g) → T'.clean g)
    {v : Place M} (hv : v ∈ RationalSet.atField M d) : TrivialAt (ι := ι) T' V v := by
  intro l hl x hx
  refine hT x (ht _ (hu _ ?_))
  rw [he]
  exact hs v hv l hl _ (inertia_le l hx)

end WeilSpectrum

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.IrreducibilityOfAnIntegralLiftOverAnyCoefficientField
section



/-! # Lifting absolute simplicity by a nonvanishing minor -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra L K]
    {ι O k G E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field k] [Field E] [Group G]
    {s : G →* GL ι O}

theorem full_from_density [IsAlgClosed k] (f : O →+* k)
    (h : Simple (byMap f s).range) :
    Dual.Denominator (fun _ _ : ι ↦ True) (f.mapMatrix ∘ fun x ↦ (s x).val) 1 := by
  intro X hX
  clear hX
  rw [one_smul]
  obtain ⟨a,rfl⟩ := h.full Reduction.Density.image_spanning X
  induction a using MonoidAlgebra.induction_on with
  | hM x =>
    rw [Patch.mat,MonoidAlgebra.lift_of]
    exact Submodule.subset_span ⟨x,rfl⟩
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul b x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem irreducible_lift [IsAlgClosed k] (f : O →+* k) (i : O →+* E)
    (hi : Function.Injective i) (h : Simple (byMap f s).range) :
    Simple (byMap i s).range := by
  classical
  let P := fun _ _ : ι ↦ True
  letI : Fintype (Cells P) := Fintype.ofFinite _
  let u := fun g ↦ (s g).val
  have hu : ∀ g, On P (u g) := fun _ _ _ hn ↦ False.elim (hn trivial)
  obtain ⟨b,hb⟩ := (span_iff_minor u f hu).mp (full_from_density f h)
  refine simple_span (P := P) (fun _ _ ↦ trivial) (one_ne_zero : (1 : E) ≠ 0)
    ((span_iff_minor u i hu).mpr ⟨b,?_⟩)
  exact fun he ↦ hb (by rw [hi (he.trans (map_zero i).symm),map_zero])


end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AbsoluteIrreducibilityOnEveryFiniteIndexPartOfTheCyclotomicKernel
section


/-! # Absolute simplicity on the intersection with every finite index subgroup after any twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2500000
open Primes SingleBlock Dwork.Correction
namespace SinglePlace
open AtCoefficient Polar Pattern
variable {K : Type u} [Field K] [NumberField K]
    {ι O E : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] [Field E]

variable [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [Nonempty ι]
    {r : GK K →* GL ι O}

omit [NumberField K] in
theorem absolute_on_kernel (A : Arithmetic.{u}) (h : SteinbergModel p r)
    (V : Subgroup (GK K)) [V.FiniteIndex] (θ : GK K →* Oˣ) (i : O →+* E)
    (hi : Function.Injective i) :
    Simple (((epsilon K p).ker ⊓ V).map (byMap i (twist r θ))) := by
  obtain ⟨k,_,_,_,f,T,ht,⟨Z⟩,he⟩ := h.realize
  obtain ⟨hr,⟨B⟩⟩ := Z.same A.fields.endDensity ht (s := byMap f r) he
  let H := (epsilon K p).ker ⊓ V
  have ha : Simple (byMap f (r.comp H.subtype)).range := by
    change Simple ((byMap f r).comp H.subtype).range
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
    exact B.restrict hr V
  have hc : (twist r θ).comp H.subtype =
      twist (r.comp H.subtype) (θ.comp H.subtype) := MonoidHom.ext fun _ ↦ rfl
  have hm : ((byMap i (twist r θ)).comp H.subtype).range =
      H.map (byMap i (twist r θ)) := by rw [MonoidHom.range_comp,Subgroup.range_subtype]
  rw [← hm]
  change Simple (byMap i ((twist r θ).comp H.subtype)).range
  rw [hc]
  exact scalar_change i (θ.comp H.subtype) (s := r.comp H.subtype)
    (across_fields A f i (s := r.comp H.subtype) hi ha)
end SinglePlace
end BUFM.PositiveBG

end
end


-- Extended755.E270
section



/-! # Distinct eigenvalues under a nonzero scalar -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes SingleBlock Dwork.Correction
open AtCoefficient Polar Pattern
universe u
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 470000
variable {K : Type u} [Field K] [NumberField K] {ι O E : Type u} [Fintype ι] [LinearOrder ι]
    [CommRing O] [Field E] {p : ℕ} [Fact p.Prime]

/-- A nonzero scalar preserves the distinctness of all eigenvalues. -/
theorem separable_homothety [IsAlgClosed E] (a : E) (ha : a ≠ 0)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (hM : M.charpoly.Separable) :
    (a • M).charpoly.Separable := by
  have hs : RegularSplit (RingHom.id E) M :=
    regularSplit_of_separable (by rw [Polynomial.map_id]; exact hM)
  obtain ⟨u,d,hd,he⟩ := hs
  change u.val * M * u.inv = diagonal d at he
  rw [← Discriminant.poly_conj u,Matrix.mul_smul,Matrix.smul_mul,he,← diagonal_smul]
  apply (Discriminant.separable_iff _).mpr
  exact Discriminant.diagonal_ne (fun i j hij ↦ hd (mul_left_cancel₀ ha hij))

theorem separable_scalar [IsAlgClosed E] (a : E) (ha : a ≠ 0)
    (M : Matrix ι ι E) (hM : M.charpoly.Separable) :
    (a • M).charpoly.Separable := by
  let e := Fintype.equivFin ι
  let f := reindexAlgEquiv E E e
  have h (N : Matrix ι ι E) : (f N).charpoly = N.charpoly := charpoly_reindex e N
  rw [← h, map_smul]
  exact separable_homothety a ha _ (by rw [h]; exact hM)

end BUFM.PositiveBG.SinglePlace
end
end


-- Extended755.E271
section


/-! # Meeting prescribed cyclotomic cosets before the choice of coefficients -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes SingleBlock Dwork.Correction
open AtCoefficient Polar Pattern
universe u
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 470000
variable {K : Type u} [Field K] [NumberField K] {ι O E : Type u} [Fintype ι] [LinearOrder ι]
    [CommRing O] [Field E] {p : ℕ} [Fact p.Prime]

variable [IsDomain O] [IsDiscreteValuationRing O] [Nonempty ι]
    {r : GK K →* GL ι O}

/-- The open set and the cyclotomic value can be prescribed before
choosing any of the coefficient embeddings. -/
theorem hit_lattice (A : Arithmetic.{u}) (h : SteinbergModel p r)
    {V : Set (GK K)} (ho : IsOpen V) {x : GK K} (hx : x ∈ V) :
    ∃ y ∈ V, epsilon K p y = epsilon K p x ∧ Discriminant.value (r y).val ≠ 0 := by
  obtain ⟨k,_,_,_,f,T,ht,⟨Z⟩,he⟩ := h.realize
  obtain ⟨hr,⟨B⟩⟩ := Z.same A.fields.endDensity ht (s := byMap f r) he
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨y,hy,hχ,hd⟩ := B.open_hit (groups_of_borel (A.charts p).borel)
    A.fields.endDensity hr ho hx
  refine ⟨y,hy,hχ,fun hz ↦ hd ?_⟩
  change Discriminant.value (f.mapMatrix (r y).val) = 0
  rw [← Discriminant.base_change,hz,map_zero]

end BUFM.PositiveBG.SinglePlace
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes SingleBlock Dwork.Correction
open AtCoefficient Polar Pattern
universe u
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 470000
variable {K : Type u} [Field K] [NumberField K] {ι O E : Type u} [Fintype ι] [LinearOrder ι]
    [CommRing O] [Field E] {p : ℕ} [Fact p.Prime]

variable [IsDomain O] [IsDiscreteValuationRing O] [Nonempty ι]
    {r : GK K →* GL ι O}

theorem hit_cyclotomic_coset (A : Arithmetic.{u}) (h : SteinbergModel p r)
    (U : Subgroup (epsilon K p).ker) (ho : IsOpen (U : Set (epsilon K p).ker))
    (x : GK K) : ∃ y ∈ U, Discriminant.value (r (y.val * x)).val ≠ 0 := by
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp ho
  have h₁ : (1 : GK K) ∈ V := by
    have h : (1 : (epsilon K p).ker) ∈ (U : Set (epsilon K p).ker) := U.one_mem
    rw [← he] at h
    exact h
  have hx : x ∈ (fun y : GK K ↦ y * x⁻¹) ⁻¹' V := by
    change x * x⁻¹ ∈ V
    rw [mul_inv_cancel]
    exact h₁
  obtain ⟨z,hz,hχ,hd⟩ := hit_lattice A h
    (hV.preimage (continuous_id.mul continuous_const)) hx
  have ht : z * x⁻¹ ∈ (epsilon K p).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hχ,mul_inv_cancel]
  refine ⟨⟨z * x⁻¹,ht⟩,?_,?_⟩
  · exact (show (⟨z * x⁻¹,ht⟩ : (epsilon K p).ker) ∈ (U : Set (epsilon K p).ker) by
      rw [← he]; exact hz)
  change Discriminant.value (r (z * x⁻¹ * x)).val ≠ 0
  rw [inv_mul_cancel_right]
  exact hd

end BUFM.PositiveBG.SinglePlace
end
end


-- Positive.JacquetTowers
section



/-! # Finite-level spectral comparison from the Jacquet data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection

open Control Spherical
variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
    {s : GK K →* Point e χ} {v : N.M.G →* Point e χ}
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000

open Adeles
variable {E A₁ X₁ : Type u} [Field E] [Algebra O E] [Fintype X₁] [DecidableEq X₁]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {H₁ : RawHecke (FixedPlace N) O (X₁ → O)} {u : FixedPlace N → Oˣ}
set_option maxHeartbeats 5000000

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [CharZero E]
    {I₁ : Type u} {T₁ : I₁ → Type u}
    {V₁ : ∀ i, (X₁ → O) →ₗ[O] (T₁ i → E)} {α : FixedPlace N → I₁ → ℕ → E}
    {r : I₁ → cmGroup ρ →* Matrix ι ι E}

open Control.Cover
variable [Nonempty ι] {θ : X.WeightIndex → Oˣ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq N.J]
    [DecidableEq X.WeightIndex] {η : Ω₀ →* Oˣ}
    {B₁ : Primes.Ground L p ρ} {b' : ℕ}
set_option maxHeartbeats 7600000

def JacquetTowers (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [TopologicalSpace E] [Algebra O E] [IsTopologicalRing E]
    (B₁ : Primes.Ground L p ρ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (D₁ : ∀ k, UnitScalars S₀ θ k) (η : Ω₀ →* Oˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ∀ H : RawHecke (GoodIndex ρ (expand S (N.run.y m))) O (X₁ → O),
      Formulas (R₀.reindex (toFixed N h)) P₁ H →
      Tower p a b' X.WeightIndex Ω₀ H (coset_labels h u s) GoodIndex.g
        (JacquetRow (F := E) (b' := b') B₁ χ S₀ θ D₁ η (expand S (N.run.y m)))
        (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Fintype X₁] [DecidableEq X₁]
    [CharZero E] [Nonempty ι] [CharZero O] [CharP (ResidueField O) p] [T2Space E] in
theorem JacquetTowers.packets {u₀ : ℕ} {D₁ : ∀ k, UnitScalars S₀ θ k}
    (h : JacquetTowers R₀ P₁ u s E B₁ S₀ θ D₁ η u₀) :
    PacketTowers R₀ P₁ u s E B₁ S₀ θ η u₀ := by
  intro a b ha hb m hd h₀ H hH
  exact (h a b ha hb m hd H hH).map_rows (fun _ _ X ↦ X.row)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
