import CoreBatch00277
import CoreBatch00259
import CoreBatch00274
import CoreBatch00256
import Positive.UniformTranslates
import CoreBatch00278
import CoreBatch00250
import CoreBatch00110
import CoreBatch00243
import BUFM.PeriodRealization
import CoreBatch00252
import CoreBatch00113
import BUFM.GroupRingCharacters
import CoreBatch00268


-- Positive.AxisTransfer
section




/-! # The same normalized ordered eigensystem survives in a smooth overrepresentation -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

theorem subgroup : D.N ≤ D.H :=
  fun g hg ↦ (D.large g).mpr ((D.small.upper g).mp hg).2

theorem conjugation : regularElement D.t n ∈ D.H.normalizer :=
  D.large.norm ⟨fun i ↦ P.π^(n-(D.e i).val),
    fun _ ↦ pow_ne_zero _ P.nonzero,D.shape.diagonal n le_rfl⟩

theorem transfer [CharZero F] (a : V →ₗ[F] W) (hi : Function.Injective a)
    (he : ∀ g v, a (r g v) = s g (a v))
    (hr : Smooth (r.comp D.N.subtype)) (hs : Smooth (s.comp D.N.subtype))
    (ho : Occurs D.e d.toDiscrete D.H r v w φ) :
    Occurs D.e d.toDiscrete D.H s (a v) w φ :=
  ⟨embedded_nonzero he hi hr hs D.subgroup D.conjugation
    (D.shape.exhausts D.small (fun _ hx ↦ (D.large _).mp hx)
      P.integral P.nonzero D.clear) ho.1,
   fun i x ↦ embedded_eigen he (ho.2 i x)⟩

end Frame

end BUFM.Control.Panel

end
end


-- Positive.FullUnitAxis
section


/-! # Comparing the full diagonal action with the normalized coordinate actions -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

def unitAxis (i : Fin n) (x : P.Fˣ) (a : ι) := if D.e a = i then x else 1

theorem unitAxis_value (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (i : Fin n) (x : P.Fˣ) :
    diagonalCharacter χ σ (D.unitAxis i x) = χ (σ (D.e.symm i)) x := by
  change (∏ a, χ (σ a) (D.unitAxis i x a)) = _
  rw [prod_eq_single_of_mem (D.e.symm i) (mem_univ _)]
  · rw [unitAxis,D.e.apply_symm_apply,if_pos rfl]
  intro a _ ha
  rw [unitAxis,if_neg (fun he ↦ ha (D.e.eq_symm_apply.mpr he)),map_one]

theorem unitAxis_matrix (i : Fin n) (x : P.Fˣ) :
    P.fullTorus ι (D.unitAxis i x) = axis D.e i x := by
  apply Units.ext
  rw [Place.torus_matrix,(axisForm _ _ _).read]
  apply congrArg Matrix.diagonal
  funext a
  change (D.unitAxis i x a).val = entryAt D.e i x a
  rw [unitAxis,entryAt]
  split <;> rfl

theorem inverse_modulus (i : Fin n) (x : P.Fˣ) :
    (D.halfModulus d hw (D.unitAxis i x))⁻¹ = w^(Torus.exponent i * d.order x) := by
  rw [halfModulus,D.unitAxis_value,Equiv.Perm.one_apply]
  change (w^(-Torus.exponent (D.e (D.e.symm i)) * d.order x))⁻¹ = _
  rw [D.e.apply_symm_apply,neg_mul,zpow_neg,inv_inv]

theorem acts_on_axis (h : Occurs D.e d.toDiscrete D.H r v w φ) (i : Fin n) (x : P.Fˣ) :
    D.normalizedJacquet d hw r (D.unitAxis i x) (Torus.image r D.H v) =
      φ i x • Torus.image r D.H v := by
  rw [normalizedJacquet,LinearMap.smul_apply,D.inverse_modulus]
  change _ • Torus.image r D.H (r (P.fullTorus ι (D.unitAxis i x)) v) = _
  rw [D.unitAxis_matrix]
  exact h.2 i x

end Frame

end BUFM.Control.Panel

end
end


-- Positive.OrderedJacquet
section


/-! # One permutation accounts for all unit and uniformizer values -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

theorem TorusFiltration.first (T : D.TorusFiltration d hw r χ) (y : D.quotient r)
    (hy : y ≠ 0) :
    ∃ m < T.length, y ∈ T.space (m+1) ∧ y ∉ T.space m := by
  suffices ∀ l, y ∈ T.space l → ∃ m < l, y ∈ T.space (m+1) ∧ y ∉ T.space m by
    exact this _ (by rw [T.top];trivial)
  intro l
  induction l with
  | zero => rw [T.zero,Submodule.mem_bot];exact fun h ↦ (hy h).elim
  | succ l ih =>
    intro h
    by_cases h' : y ∈ T.space l
    · obtain ⟨m,hm,y₀,y₁⟩ := ih h'
      exact ⟨m,hm.trans (Nat.lt_succ_self l),y₀,y₁⟩
    exact ⟨l,Nat.lt_succ_self _,h,h'⟩

theorem TorusFiltration.ordered (T : D.TorusFiltration d hw r χ)
    (ho : Occurs D.e d.toDiscrete D.H r v w φ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, χ (D.e.symm (σ i)) = φ i := by
  obtain ⟨m,hm,hy,hn⟩ := T.first D d hw _ ho.1
  refine ⟨D.e.toEquiv.permCongr (T.perm m),fun i ↦ ?_⟩
  rw [Equiv.permCongr_apply]
  change χ (D.e.symm (D.e (T.perm m (D.e.symm i)))) = _
  rw [D.e.symm_apply_apply]
  ext x
  have ht := T.quotient m hm (D.unitAxis i x) _ hy
  rw [D.acts_on_axis d hw ho,D.unitAxis_value,← sub_smul] at ht
  by_contra h
  exact hn (((T.space m).smul_mem_iff (sub_ne_zero.mpr (Ne.symm h))).mp ht)

end Frame

end BUFM.Control.Panel

end
end


-- Positive.OrdinaryFrame
section




/-! # Specializing the upper Borel calculation to an ordinary place -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

open Periods
variable [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {q : ℕ} {I : Type u} [Group I]
    {δ : I →* P.Fˣ}

/-- Use the same ordering, lattice, normalization and upper unipotent in
the Jacquet calculation and the ordinary calculation. -/
def ordinary (hq : Fintype.card P.K = q) (hc : IsCompact (D.N : Set (Matrix ι ι P.F)ˣ))
    (hr : IrreducibleSmooth (P := P) r) : SmoothPrincipal F n q where
  ι := ι
  e := D.e
  F := P.F
  O := P.O
  ϖ := P.uniformizer
  mem := P.integral
  clear := D.clear
  ord := d.toDiscrete
  k := P.K
  size := hq
  red := P.red
  onto := P.onto
  ker x := by
    rw [P.kernel]
    exact ⟨fun ⟨a,h⟩ ↦ ⟨a,Subtype.ext h⟩,fun ⟨a,h⟩ ↦ ⟨a,congrArg Subtype.val h⟩⟩
  N := D.N
  H := D.H
  small := D.small.upper
  large := D.large
  s := D.t
  zero := D.zero
  elem := D.shape
  W := V
  r := r
  compact := isCompact_iff_compactSpace.mp hc
  smooth v := by
    obtain ⟨U,hU⟩ := hr.smooth v
    exact ⟨U.comap D.N.subtype continuous_subtype_val,fun g hg ↦ hU g.val hg⟩

def supportOf (D : Frame P ι n) (w : F) (δ : I →* P.Fˣ) (χ : ι → P.Fˣ →* F) :
    SmoothPrincipal.Support I F n where
  frob i := w^(n-1) * χ (D.e.symm i) P.uniformizer
  inertia i u := χ (D.e.symm i) (δ u)

end Frame

end BUFM.Control.Panel

end
end


-- Positive.OrdinarySupport
section


/-! # Normalized Jacquet support at an ordinary prime by the geometrical lemma -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000

open Periods
variable [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {q : ℕ} {I : Type u} [Group I]
    {δ : I →* P.Fˣ}

variable (hq : Fintype.card P.K = q) (hc : IsCompact (D.N : Set (Matrix ι ι P.F)ˣ))
    (hr : IrreducibleSmooth (P := P) r) (δ : I →* P.Fˣ)

theorem onJacquet [CharZero F] (h : D.GeometricalLemma d hw)
    (E : D.PrincipalEmbedding d hw r χ) :
    (D.ordinary d hq hc hr).OnJacquet δ w (D.supportOf w δ χ) := by
  intro v φ ho
  have hs := D.transfer d E.map E.inj E.equiv (hr.on_compact _ hc)
    (compact_smooth _ hc) (φ := φ) ho
  obtain ⟨T⟩ := h χ E.smooth
  obtain ⟨σ,hσ⟩ := T.ordered D d hw hs
  refine ⟨σ,fun i ↦ ⟨?_,fun t ↦ ?_⟩⟩
  · change w^(n-1) * χ (D.e.symm (σ i)) P.uniformizer = w^(n-1) * φ i P.uniformizer
    exact congrArg (fun ψ ↦ w^(n-1) * ψ P.uniformizer) (hσ i)
  change χ (D.e.symm (σ i)) (δ t) = φ i (δ t)
  exact congrArg (fun ψ ↦ ψ (δ t)) (hσ i)

end Frame

end BUFM.Control.Panel

end
end


-- Positive.ModulusAsAnAxisSum
section



/-! # The positive roots and the powers of the Borel modulus -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000


open Isobaric.Chamber

theorem order_sum (o : ι → ℤ) :
    orderSum o = ∑ i, -Torus.exponent (D.e i) * o i := by
  have he (i l : ι) : (if i < l then o l - o i else 0) =
      (if i < l then o l else 0) - (if i < l then o i else 0) := by
    split <;> simp
  simp_rw [orderSum,he,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i l ↦ if i < l then o l else 0),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (∑ l, if l < i then o i else 0) = ∑ a ∈ Iio (D.e i), o i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij' (fun l _ ↦ D.e l) (fun a _ ↦ D.e.symm a)
    · simp
    · intro a ha
      simp only [mem_Iio] at ha
      refine mem_filter.mpr ⟨mem_univ _,D.e.lt_iff_lt.mp ?_⟩
      rwa [D.e.apply_symm_apply]
    · simp
    · simp
    · simp
  have hl : (∑ l, if i < l then o i else 0) = ∑ a ∈ Ioi (D.e i), o i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij' (fun l _ ↦ D.e l) (fun a _ ↦ D.e.symm a)
    · simp
    · intro a ha
      simp only [mem_Ioi] at ha
      refine mem_filter.mpr ⟨mem_univ _,D.e.lt_iff_lt.mp ?_⟩
      rwa [D.e.apply_symm_apply]
    · simp
    · simp
    · simp
  rw [hi,hl,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Fin.card_Iio,Fin.card_Ioi,← sub_mul]
  congr 1
  unfold Torus.exponent
  have hm := (D.e i).isLt
  omega

end Frame
end BUFM.Control.Panel

end
end


-- Positive.UnramifiedNormalizationAtTheBorel
section


/-! # The two normalizations of induction agree on unramified characters -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000


open Isobaric.Chamber

theorem unramified_inducing (a : Fˣ) (z : ι → F) (hz : ∀ i, z i ≠ 0) :
    D.borelCharacter d a.ne_zero (fun i ↦ d.unramified (hz i)) = inducing d a z hz := by
  have hp (s : Finset ι) (o : ι → ℤ) : (∏ i ∈ s, a.val ^ o i) = a.val ^ (∑ i ∈ s, o i) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [prod_insert hx,sum_insert hx,ih,zpow_add₀ a.ne_zero]
  apply MonoidHom.ext
  intro b
  change (∏ i, a.val ^ (-Torus.exponent (D.e i) * orders d b i)) * (∏ i, z i ^ orders d b i) =
      a.val ^ orderSum (orders d b) * (∏ i, z i ^ orders d b i)
  rw [D.order_sum,hp]

end Frame
end BUFM.Control.Panel

end
end


-- Positive.ReindexFormulas
section


/-! # Omitting the spherical places where the level is raised -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

variable {I' : Type u}
namespace RawHecke

def reindex (H : RawHecke I O M) (f : I' → I) : RawHecke I' O M where
  D := H.D
  T := H.T ∘ f
  different z := H.different (f z)
  spherical z v := H.spherical (f z) (f v)

end RawHecke

namespace Adeles
variable {G X : Type u} {R : Representatives G I} {P : Level G X}
    {H : RawHecke I O (X → O)}

def Representatives.reindex (R : Representatives G I) (f : I' → I) :
    Representatives G I' := ⟨R.positive,R.good ∘ f⟩

theorem Formulas.reindex (h : Formulas R P H) (f : I' → I) :
    Formulas (R.reindex f) P (H.reindex f) := ⟨h.ordinary,fun i ↦ h.spherical (f i)⟩

end Adeles

end BUFM.Control

end
end


-- Positive.PermuteParameter
section



/-! # A single filtered parameter suffices for every ordering -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Permutation
variable (σ : Equiv.Perm (Fin n))


def parameter (he : ∀ i : Fin n, b i.val = a (σ i).val)
    (D : FilteredParameter R u θ ε ν a) :
    FilteredParameter R u (θ ∘ σ) ε ν b where
  M := operator σ F D.M
  Φ := operator σ F D.Φ
  comm := by rw [← diagonal σ he,← map_mul,D.comm,map_mul]
  nil := by rw [← diagonal σ he,← map_sub];exact D.nil.map _
  monodromy := by rw [← map_mul,D.monodromy,map_smul,map_mul]
  S := D.S
  B := filtration σ ∘ D.B
  L := D.L
  period h := comparison σ he (D.period ((operator σ F).injective
    (h.trans (diagonal σ he).symm)))
  rankOne := D.rankOne

end Permutation

namespace SmoothPrincipal
variable {T : Support I F n}

def AtSupport (T : Support I F n) (R : G →* Matrix ι ι F) (u : I →* G)
    (ε : I → F) (ν : Slope F q) :=
  ∃ a : ℕ → F, (∀ i : Fin n, a i.val = T.frob i) ∧
    Nonempty (FilteredParameter R u T.inertia ε ν a)

theorem AtSupport.orders (h : AtSupport T R u ε ν) : HasPeriods T R u ε ν := by
  obtain ⟨a,ha,⟨D⟩⟩ := h
  intro σ b hb _
  exact ⟨Permutation.parameter σ (fun i ↦ (hb i).trans (ha (σ i)).symm) D⟩

end SmoothPrincipal

end BUFM.Periods

end
end


-- Positive.SatakeSummand
section




/-! # Spherical action on the global space of automorphic functions -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}

variable {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι P.F →* Module.End F W}

open Adeles
variable {A Y : Type u} {Q : Level A Y} {L : Translates A} {s₀ : Set (Y → F)} {y : Y → F}

variable [MulAction (GL ι P.F) A]

theorem at_level [CharZero F] (M : PrincipalImage d w z r)
    (C : ActionModel (fun g a ↦ g⁻¹ • a) r)
    (hq : w.val ^ 2 = (Fintype.card P.K : F))
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι))
    (hl : Lists (P.hyp ι) (step P D.val) L)
    (hk : Q.Fixed (P.hyp ι)) (u : W) (hy : C.Over Q u y) :
    Eigen Q L y (sphericalValues w z j) := by
  obtain ⟨X,fx,R,rfl⟩ := hl
  have hf : u ∈ FixSpace (r.comp (P.hyp ι).subtype) := fun k ↦
    hy.fixed k.val (fun a ↦ hk a k)
  intro a
  have he := congrFun (congrArg C.f (M.on_target R hq hi u hf)) a
  rw [LinearMap.sum_apply,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,hy] at he
  refine Eq.trans ?_ he
  change (∑ i, y (Q.π ((R.line i)⁻¹ • a))) = _
  exact Finset.sum_congr rfl fun i _ ↦ by rw [C.translate,hy]

omit [LinearOrder ι] in
theorem relabel {κ : Type u} [Fintype κ] (e : κ ≃ ι) :
    sphericalValues w (z ∘ e) j = sphericalValues w z j := by
  rw [sphericalValues,sphericalValues,Fintype.card_congr e]
  have he : (univ : Finset κ).map e.toEmbedding = univ :=
    map_univ_of_surjective e.surjective
  rw [← he,map_val,Multiset.map_map]
  rfl

end BUFM.Isobaric.Chamber

end
end


-- Positive.SphericalModel
section



/-! # The local representation at a split place with hyperspecial level -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel

open Adeles Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}

/-- Only degrees up to the rank are needed. We extend the indexing set
by repeating the last operator. -/
def labels (w : Fˣ) (z : ι → F) (j : ℕ) :=
  sphericalValues w z (min j (Fintype.card ι))

theorem labels_of_le (h : j ≤ Fintype.card ι) : labels w z j = sphericalValues w z j := by
  rw [labels,min_eq_left h]

/-- No eigenvalue formula is imposed on the finite level summand. -/
structure SphericalModel (Q : Level A Y) (R : ℕ → Translates A)
    (s : Set (Y → F)) (w : Fˣ) (z : ι → F) (q : ℕ) where
  κ : Type u
  [fin : Fintype κ]
  [ord : LinearOrder κ]
  e : κ ≃ ι
  P : Panel.Place.{u}
  d : P.Valuation
  size : Fintype.card P.K = q
  [act : MulAction (GL κ P.F) A]
  fixed : Q.Fixed (P.hyp κ)
  steps : ∀ j, ∃ D : Places κ (min j (Fintype.card ι)), Lists (P.hyp κ) (step P D.val) (R j)
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  r : GL κ P.F →* Module.End F W
  image : PrincipalImage d w (z ∘ e) r
  C : ActionModel (fun g (a : A) ↦ g⁻¹ • a) r
  contains : ∀ y ∈ s, ∃ u, C.Over Q u y

attribute [instance] SphericalModel.fin SphericalModel.ord SphericalModel.add SphericalModel.mod

theorem SphericalModel.eigen [CharZero F] (M : SphericalModel Q R s w z q)
    (hq : w.val ^ 2 = (q : F)) (j : ℕ) (hy : y ∈ s) : Eigen Q (R j) y (labels w z j) := by
  letI := M.act
  obtain ⟨D,hD⟩ := M.steps j
  obtain ⟨u,hu⟩ := M.contains y hy
  rw [labels,← relabel M.e]
  exact at_level M.image M.C (M.size.symm ▸ hq) (iwasawa M.d M.κ) hD M.fixed u hu

end BUFM.Isobaric.Chamber

end
end


-- Positive.UnramifiedDescent
section



/-! # Unramified compatibility before the Galois twist -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel

open Adeles Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}

variable [DecidableEq ι] {M : Matrix ι ι F} {u : Fˣ}

/-- At a place of strong base change compare with the unshifted
Frobenius polynomial of the initial cuspidal representation. -/
structure Match (Q : Level A Y) (R : ℕ → Translates A) (s : Set (Y → F))
    (q : ℕ) (M : Matrix ι ι F) (u : Fˣ) where
  w : Fˣ
  square : w.val ^ 2 = (q : F)
  z : ι → F
  comparison : (u.inv • M).charpoly =
    (w.val ^ (Fintype.card ι - 1) • diagonal z).charpoly
  model : SphericalModel Q R s w z q

namespace Match
variable (D : Match Q R s q M u)

def values := labels D.w D.z

theorem parameter : Spherical.Parameter q M D.values u.val := by
  refine ⟨D.w.val,D.z,D.w.ne_zero,D.square,?_,fun j _ hj ↦ labels_of_le hj⟩
  have h := equal_scale D.comparison u
  rwa [smul_smul,u.val_inv,one_smul,smul_smul] at h

theorem eigen [CharZero F] (hy : y ∈ s) (j : ℕ) : Eigen Q (R j) y (D.values j) :=
  D.model.eigen D.square _ hy

end Match

end BUFM.Isobaric.Chamber

end
end


-- Positive.RestrictSpherical
section


/-! # Restriction of an unramified local model to a subspace -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel

open Adeles Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}

def SphericalModel.restrict {t : Set (Y → F)} (D : SphericalModel Q R s w z q) (h : t ⊆ s) :
    SphericalModel Q R t w z q where
  κ := D.κ
  fin := D.fin
  ord := D.ord
  e := D.e
  P := D.P
  d := D.d
  size := D.size
  act := D.act
  fixed := D.fixed
  steps := D.steps
  W := D.W
  add := D.add
  mod := D.mod
  r := D.r
  image := D.image
  C := D.C
  contains y hy := D.contains y (h hy)

end BUFM.Isobaric.Chamber

end
end


-- Positive.SenLine
section


/-! # Tate twist to weight zero on the one-dimensional graded piece -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil

/-- Statements about characters supplied by the period functor. The
weight convention assigns -1 to the cyclotomic character. In the
weight-zero implication one views the character by restriction of
scalars to Q_p. The finite-image implication is the Weil action on a
potentially unramified representation. -/
structure CharacterLaws (u : I →* G) (ε : I → F) (L : Lines G I F) where
  cyc : G →* F
  convention : ∀ t, ε t = (cyc (u t))⁻¹
  weight : (G →* F) → ℤ → Prop
  inertia : (G →* F) → I → F
  data : ∀ δ τ b, L δ τ b → weight δ b ∧ inertia δ = τ
  twist : ∀ δ k, weight δ k → weight (δ * cyc) (k-1)
  inertia_twist : ∀ δ k, weight δ k → inertia (δ * cyc) = inertia δ
  /-- Sen, Invent. Math. 62 (1980), corollary to Theorem 11. -/
  sen : ∀ δ, weight δ 0 → Set.Finite (Set.range (fun t ↦ δ (u t)))
  finite : ∀ δ, weight δ 0 → Set.Finite (Set.range (fun t ↦ δ (u t))) →
    ∀ t, inertia δ t = δ (u t)

namespace CharacterLaws
variable (D : CharacterLaws u ε L)

theorem zero_weight {δ : G →* F} (b : ℕ) (h : D.weight δ b) :
    D.weight (δ * D.cyc^b) 0 ∧ D.inertia (δ * D.cyc^b) = D.inertia δ := by
  induction b generalizing δ with
  | zero => simpa only [pow_zero,mul_one,Nat.cast_zero] using And.intro h (rfl : D.inertia δ = _)
  | succ b ih =>
    have ht := D.twist δ _ h
    rw [Nat.cast_succ,add_sub_cancel_right] at ht
    obtain ⟨h₀,he⟩ := ih ht
    rw [pow_succ',← mul_assoc]
    exact ⟨h₀,he.trans (D.inertia_twist δ _ h)⟩

include D in
theorem rank_one : RankOne u ε L := by
  intro δ τ b h t
  obtain ⟨hw,rfl⟩ := D.data _ _ _ h
  obtain ⟨h₀,he⟩ := D.zero_weight b hw
  have hh := D.finite _ h₀ (D.sen _ h₀) t
  rw [he,MonoidHom.mul_apply,MonoidHom.pow_apply] at hh
  have hn := ((Group.isUnit (u t)).map D.cyc).ne_zero
  rw [D.convention,hh,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero b hn),mul_one]

end CharacterLaws

end Weil

end BUFM.Periods

end
end


-- Positive.CompactDeck
section




/-! # The old and coefficient-prime diagonal cover from the compact level -/
noncomputable section
namespace BUFM.Control.Adeles
open MulAction IsLocalRing
universe u v w
set_option maxHeartbeats 440000


variable {A X Y Z : Type u}

variable {T : CompactPoints A} {p b u₀ : ℕ} {ι V J D : Type u}
    [Fintype ι] [LinearOrder ι] [Fintype V] [Fintype J] [CommGroup D]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] {d : Deck p u₀ ι D O K}

def threshold (d : Deck p u₀ ι D O K) :=
  Classical.choose (Filter.eventually_atTop.mp d.sufficiently_fine)

omit [LinearOrder ι] [Fintype J] in
theorem fine_of_depth (h : threshold d ≤ b) : d.Fine b :=
  Classical.choose_spec (Filter.eventually_atTop.mp d.sufficiently_fine) b h

variable [Fact p.Prime] [MulAction D Y] {P : Level A X} {Q : Level A Y}

inductive CompactDeck (T : CompactPoints A) (p : ℕ) [Fact p.Prime] (ι D : Type u)
    [Fintype ι] [LinearOrder ι] [CommGroup D] [MulAction D Y]
    (P : Level A X) (Q : Level A Y) : Prop
  | diagonal {V J : Type u} [Fintype V] [Fintype J]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]
    {U : Subgroup T.H} {χ : U →* D} {u₀ b : ℕ} {d : Deck p u₀ ι D O K}
    (C : Coordinates T.Γ χ d b) (hu : IsCompact (U : Set T.H))
    (hs : Function.Surjective χ) (k : Kernel (via T Q) χ) (e : Realizes (via T Q) χ)
    (h : (via T P).By U) (hf : threshold d ≤ b) (he : bound p (O d.place) ι ≤ u₀)

theorem CompactDeck.cover (h : CompactDeck T p ι D P Q) (hg : IsPGroup p D) :
    ∃ C : Cover PUnit.{u+1} D X Y, P.Compatible Q C.π := by
  cases h with
  | diagonal C hu hs k e h hf he =>
    obtain ⟨B,hB⟩ := C.cover hu hs k e h (trivial_parallel (Δ:=PUnit.{u+1}) _ _)
      (fine_of_depth hf) he hg
    exact ⟨B,via_compatible T hB⟩

open Patch.Coefficients
variable {ιw Ω : Type u} [CommGroup Ω] {a : ℕ}

omit [Fact p.Prime] in
theorem factors_pgroup (h : IsPGroup p Ω) : IsPGroup p (Factors ιw Ω p a) :=
  Cover.power_product Cover.power_diagonal h

end BUFM.Control.Adeles

end
end


-- Positive.ProjectionFromFunctions
section



/-! # Projection of integral functions at every auxiliary place at once -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
open Jacquet
variable {F M Y I J ι O : Type u} [Field F] [Fintype ι] [LinearOrder ι] [CommRing O]
    [Algebra O F] {L : J → Panel.Place.{u}} [MulAction (Panel.ProductGroup L ι) M]
    {P : Level M Y} {D : Subgroup (Panel.ProductGroup L ι)} {V : I → Submodule F (M → F)}
    {i j : I} {x : M → F}

namespace AtLevel
variable (A : AtLevel P D V) {E : Type u} [Fintype E] [DecidableEq E]
    {T : E → Type u} {S : FiniteSpectrum Y E T F} {r : E → I}
    {e : E}

variable (a : ∀ e, Set.range (S.inc e) = (restricted P V (r e) : Set (Y → F)))
    (hr : Function.Injective r)

/-- An extension to the full function space, canonical on the direct sum.
No coordinates on an automorphic constituent are assumed. -/
def productProjection (O : Type u) [CommRing O] [Algebra O F]
    (hr : Function.Injective r) (e : E) :
    Panel.ProductProjection P (S.component O e) (A.action (r e)) (lift a e) where
  space := ⊤
  proj := (A.slice (r e)).comp (⊤ : Submodule F (M → F)).subtype
  contains _ _ := Submodule.mem_top
  projects g x := A.translates a hr e g (FiniteSpectrum.up O F Y x)

end AtLevel

end Pieces
end BUFM.Control.Adeles

end
end
