import CoreBatch00259
import CoreBatch00248
import CoreBatch00258
import CoreBatch00256
import CoreBatch00391
import BUFM.InvariantEigenline
import BUFM.RightCosetReindex
import BUFM.TranslationSum
import CoreBatch00315
import CoreBatch00255
import CoreBatch00241
import CoreBatch00113
import CoreBatch00236
import CoreBatch00280


-- Positive.JacquetTorusLattice
section





/-! # The full torus and the uniformizer translations on Jacquet coinvariants -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

def torusAction : (ι → P.Fˣ) →* Module.End F (D.quotient r) where
  toFun t := Torus.action r D.H _ (D.full_norm t)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (coinvKer r D.H).mkQ_surjective x
    change Torus.image r D.H (r (P.fullTorus ι 1) v) = Torus.image r D.H v
    rw [map_one,map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (coinvKer r D.H).mkQ_surjective x
    change Torus.image r D.H (r (P.fullTorus ι (a*b)) v) =
      Torus.image r D.H (r (P.fullTorus ι a) (r (P.fullTorus ι b) v))
    rw [map_mul,map_mul]; rfl

theorem upper_action (b : P.standardB ι) (v : V) :
    Torus.image r D.H (r b.val v) =
      D.torusAction r (P.diagonalMap ι b) (Torus.image r D.H v) := by
  let t : P.standardB ι := ⟨_,Place.torus_upper (P.diagonalMap ι b)⟩
  have h : (b*t⁻¹).val ∈ D.H := by
    rw [D.large]
    refine ⟨fun i j hij ↦ Place.upper_entry _ hij,fun i ↦ ?_⟩
    have ht : P.diagonalMap ι t = P.diagonalMap ι b := Place.torus_project _
    rw [← Place.read_upper,map_mul,map_inv,ht,mul_inv_cancel];rfl
  change _ = Torus.image r D.H (r t.val v)
  have ht := Torus.fixed r h (r t.val v)
  rw [← Module.End.mul_apply,← map_mul,← Subgroup.coe_mul,inv_mul_cancel_right] at ht
  exact ht

def powers (P : Place.{u}) (ι : Type u) :
    Multiplicative (ι → ℤ) →* (ι → P.Fˣ) :=
  MonoidHom.mk' (fun a i ↦ P.uniformizer ^ (a.toAdd i)) (fun a b ↦ by
    funext i
    exact zpow_add _ _ _)

theorem compact_diagonal (u : ι → P.Oˣ) :
    P.fullTorus ι (fun i ↦ P.unitEmbed (u i)) ∈ P.hyp ι := by
  let g : (Matrix ι ι P.O)ˣ := Units.mk
    (diagonal fun i ↦ (u i).val) (diagonal fun i ↦ (u i).inv)
    (by rw [diagonal_mul_diagonal]; simp [Units.val_inv,diagonal_one])
    (by rw [diagonal_mul_diagonal]; simp [Units.inv_val,diagonal_one])
  refine ⟨g,Units.ext ?_⟩
  ext i j
  change P.O.subtype (diagonal (fun i ↦ (u i).val) i j) =
    diagonal (fun i ↦ (P.unitEmbed (u i)).val) i j
  simp only [diagonal_apply]
  split <;> rfl

theorem mod_compact (d : P.Valuation) (t : ι → P.Fˣ) :
    ∃ (a : Multiplicative (ι → ℤ)) (k : P.hyp ι),
      P.fullTorus ι t = P.fullTorus ι (powers P ι a) * k.val := by
  choose x hx z hz using fun i ↦ d.toDiscrete.decompose (t i)
  choose u hu using fun i ↦ d.preimage (hx i)
  refine ⟨Multiplicative.ofAdd z,⟨_,compact_diagonal (P:=P) u⟩,?_⟩
  dsimp only
  rw [← map_mul]
  apply congrArg
  funext i
  rw [Pi.mul_apply,hu i]
  exact hz i

end BUFM.Control.Panel.Frame

end
end


-- Positive.JacquetCharacterQuotient
section



/-! # An ordinary character quotient from Iwasawa decomposition and smoothness -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

variable [TopologicalSpace (Matrix ι ι P.F)ˣ] [IsTopologicalGroup (Matrix ι ι P.F)ˣ]
    {r} (h : IrreducibleSmooth (P:=P) r)

omit [IsTopologicalGroup (Matrix ι ι P.F)ˣ] in
include h in
theorem orbit_span (v : V) (hv : v ≠ 0) :
    Submodule.span F (Set.range fun g ↦ r g v) = ⊤ := by
  let U := Submodule.span F (Set.range fun g ↦ r g v)
  have hu : ∀ g, ∀ x ∈ U, r g x ∈ U := by
    intro g
    suffices U ≤ U.comap (r g) from fun _ hx ↦ this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.mem_comap.mpr
    exact Submodule.subset_span ⟨g*a,by simp [Module.End.mul_apply]⟩
  rcases h.simple U hu with he|he
  · have hv' : v ∈ U := Submodule.subset_span ⟨1,by simp⟩
    rw [he] at hv'
    exact (hv hv').elim
  exact he

include h in
theorem special_range (hc : IsCompact (P.hyp ι : Set (Matrix ι ι P.F)ˣ)) (v : V) :
    (Set.range (fun k : P.hyp ι ↦ Torus.image r D.H (r k.val v))).Finite := by
  obtain ⟨L,hL,hl⟩ := h.on_compact _ hc v
  let s (k : P.hyp ι) := Torus.image r D.H (r k.val v)
  apply (Set.finite_range fun a : P.hyp ι ⧸ L ↦ s a.out).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨k,?_⟩
  obtain ⟨l,he⟩ := QuotientGroup.mk_out_eq_mul L k
  have hl' : r l.val.val v = v := hl _ l.prop
  dsimp only [s]
  rw [he,Subgroup.coe_mul,map_mul,Module.End.mul_apply,hl']

include h in
theorem jacquet_character [IsAlgClosed F] (d : P.Valuation)
    (hc : IsCompact (P.hyp ι : Set (Matrix ι ι P.F)ˣ)) [Nontrivial (D.quotient r)] :
    ∃ f : D.quotient r →ₗ[F] F, f ≠ 0 ∧ ∃ μ : (ι → P.Fˣ) →* F,
      ∀ t v, f (D.torusAction r t v) = μ t * f v := by
  haveI := h.nonzero
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  apply SpectralFibre.lattice (D.torusAction r) (powers P ι) _ (D.special_range h hc v)
  intro U hU
  have hs : Submodule.span F (Set.range fun g ↦ r g v) ≤
      U.comap (Torus.image r D.H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨b,k,rfl⟩ := Isobaric.Chamber.iwasawa d ι g
    apply Submodule.mem_comap.mpr
    dsimp only
    rw [map_mul,Module.End.mul_apply,D.upper_action]
    obtain ⟨a,l,he⟩ := mod_compact d (P.diagonalMap ι b)
    change Torus.image r D.H (r (P.fullTorus ι (P.diagonalMap ι b)) (r k.val v)) ∈ U
    rw [he,map_mul,Module.End.mul_apply,← Module.End.mul_apply (r l.val),← map_mul]
    exact hU a _ ⟨l*k,rfl⟩
  rw [orbit_span h v hv] at hs
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := (coinvKer r D.H).mkQ_surjective x
  exact hs (show y ∈ (⊤ : Submodule F V) from trivial)

end BUFM.Control.Panel.Frame

end
end


-- Positive.DescendingTheTorusActionThroughUnitCoinvariants
section


/-! # The action of the torus on coinvariants by a subgroup -/
noncomputable section
namespace BUFM.Control.SpectralFibre
open Matrix Module Jacquet
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 270000
variable {T F V ι : Type u} [CommGroup T] [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (A : T →* End F V) (U : Subgroup T)

namespace UnitQuotient

def act : T →* End F (V ⧸ coinvKer A U) where
  toFun t := Torus.action A U t (by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    rw [mul_comm t g,mul_inv_cancel_right])
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (coinvKer A U).mkQ_surjective x
    change Torus.image A U (A 1 v) = Torus.image A U v
    rw [map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (coinvKer A U).mkQ_surjective x
    change Torus.image A U (A (a*b) v) = Torus.image A U (A a (A b v))
    rw [map_mul]
    rfl

theorem project (t : T) (v : V) :
    act A U t (Torus.image A U v) = Torus.image A U (A t v) := rfl

end UnitQuotient
end BUFM.Control.SpectralFibre

end
end


-- Positive.ACharacterQuotientTrivialOnTheUnits
section



/-! # Forcing the character quotient to be trivial on a prescribed subgroup -/
noncomputable section
namespace BUFM.Control.SpectralFibre
open Matrix Module Jacquet
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 270000
variable {T F V ι : Type u} [CommGroup T] [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] (A : T →* End F V) (U : Subgroup T)

namespace UnitQuotient

theorem character [IsAlgClosed F] [CharZero F]
    (j : Multiplicative (ι → ℤ) →* T) (S : Set V)
    (hS : S.Finite) (hg : ∀ L : Submodule F V, (∀ a, ∀ v ∈ S, A (j a) v ∈ L) → L = ⊤)
    (hs : Smooth (A.comp U.subtype)) {x : V} (hx : x ≠ 0)
    (h : ∀ t : U, A t.val x = x) :
    ∃ f : V →ₗ[F] F, f ≠ 0 ∧ ∃ μ : T →* F,
      (∀ t v, f (A t v) = μ t * f v) ∧ ∀ t ∈ U, μ t = 1 := by
  let p := Torus.image A U
  have hsur : Function.Surjective p := (coinvKer A U).mkQ_surjective
  haveI : Nontrivial (V ⧸ coinvKer A U) := by
    refine ⟨p x,0,fun he ↦ hx ?_⟩
    exact fixed_injective hs ((Submodule.Quotient.mk_eq_zero _).mp he) h
  have hspan (L : Submodule F (V ⧸ coinvKer A U))
      (hl : ∀ a, ∀ v ∈ p '' S, act A U (j a) v ∈ L) : L = ⊤ := by
    have he := hg (L.comap p) (fun a v hv ↦ hl a _ ⟨v,hv,rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨v,rfl⟩ := hsur z
    exact show v ∈ L.comap p from he.symm ▸ Submodule.mem_top
  obtain ⟨g,hg',μ,hμ⟩ := lattice (act A U) j (p '' S) (hS.image p) hspan
  have hn : g.comp p ≠ 0 := by
    intro he
    apply hg'
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := hsur z
    exact DFunLike.congr_fun he v
  refine ⟨g.comp p,hn,μ,fun t v ↦ hμ t (p v),?_⟩
  intro t ht
  obtain ⟨v,hv⟩ : ∃ v, g (p v) ≠ 0 := by
    by_contra hzero
    apply hn
    apply LinearMap.ext
    exact fun v ↦ not_not.mp fun hne ↦ hzero ⟨v,hne⟩
  apply mul_right_cancel₀ hv
  rw [one_mul,← hμ]
  exact congrArg g (Torus.fixed A ht v)

end UnitQuotient
end BUFM.Control.SpectralFibre

end
end


-- Positive.CommonOrdinaryLine
section


/-! # A common line in the ordinary part of a local Hecke module -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Module
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

def Invariant (T : I → Module.End F W) (Y : Submodule F W) : Prop :=
  ∀ i, ∀ x ∈ Y, T i x ∈ Y

def Commuting (T : I → Module.End F W) (Y : Submodule F W) : Prop :=
  ∀ i j, ∀ x ∈ Y, T i (T j x) = T j (T i x)

theorem joint [IsAlgClosed F] (S : Finset I) (Y : Submodule F W)
    [FiniteDimensional F Y] (hY : Y ≠ ⊥) (hs : Invariant T Y) (hc : Commuting T Y) :
    ∃ x ∈ Y, x ≠ 0 ∧ ∀ i ∈ S, ∃ a : F, T i x = a • x := by
  classical
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff Y).mp hY
    exact ⟨x,hx,hn,by simp⟩
  | @insert i S _ ih =>
    haveI := Submodule.nontrivial_iff_ne_bot.mpr hY
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue ((T i).restrict (hs i))
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    let Z := Y ⊓ (T i).eigenspace a
    have hin : Z ≤ Y := inf_le_left
    haveI := Submodule.finiteDimensional_of_le hin
    have he : Z ≠ ⊥ := by
      refine (Submodule.ne_bot_iff Z).mpr ⟨x.val,⟨x.prop,?_⟩,fun h ↦ hx.2 (Subtype.ext h)⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg Subtype.val hx.apply_eq_smul
    have ht : Invariant T Z := by
      rintro j y ⟨hy,he⟩
      refine ⟨hs j y hy,?_⟩
      apply Module.End.mem_eigenspace_iff.mpr
      rw [hc i j y hy,Module.End.mem_eigenspace_iff.mp he,map_smul]
    obtain ⟨y,hy,hn,ht⟩ := ih Z he ht (fun i j z hz ↦ hc i j z (hin hz))
    refine ⟨y,hin hy,hn,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨a,Module.End.mem_eigenspace_iff.mp hy.2⟩
    exact ht j hj

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.OrdinaryHeckeSums
section




/-! # Unnormalized double cosets and commutation on fixed vectors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

variable {G J : Type u} [Group G] [Fintype I] [Fintype J] {N K : Subgroup G}
    {s t : G} {r : G →* Module.End F W} {x : W}

def Fixed (r : G →* Module.End F W) (K : Subgroup G) (x : W) : Prop :=
  ∀ k : K, r k.val x = x

theorem sum_eq (R : OrdinaryReps N s I) (T : OrdinaryReps N s J) (hx : Fixed r N x) :
    positiveSum r R x = positiveSum r T x := by
  obtain ⟨e,v,he⟩ := R.reindex T
  rw [positiveSum,positiveSum,LinearMap.sum_apply,LinearMap.sum_apply]
  refine Fintype.sum_equiv e _ _ (fun i ↦ ?_)
  rw [he,map_mul,Module.End.mul_apply,hx]

theorem multiply (R : OrdinaryReps N s I) (T : OrdinaryReps N t J)
    (hs : Contracts N s) (ht : Contracts N t) (r : G →* Module.End F W) (x : W) :
    positiveSum r R (positiveSum r T x) = positiveSum r (R.product T hs ht) x := by
  rw [positiveSum,positiveSum,positiveSum,LinearMap.sum_apply,LinearMap.sum_apply,
    LinearMap.sum_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have he : (R.product T hs ht).line (i,j) = R.line i * T.line j := R.head_read T hs _
  rw [he,map_mul,Module.End.mul_apply]

theorem commute (R : OrdinaryReps N s I) (T : OrdinaryReps N t J)
    (hs : Contracts N s) (ht : Contracts N t) (hc : s*t = t*s) (hx : Fixed r N x) :
    positiveSum r R (positiveSum r T x) = positiveSum r T (positiveSum r R x) := by
  rw [multiply R T hs ht,multiply T R ht hs]
  exact same _ _ hc hx
where
  same {a b : G} (P : OrdinaryReps N a (I × J)) (Q : OrdinaryReps N b (J × I)) (h : a = b)
      (hy : Fixed r N x) : positiveSum r P x = positiveSum r Q x := by
    subst b
    exact sum_eq P Q hy

def atLevel (h : PositiveStep N K K s) (R : OrdinaryReps N s I) : OrdinaryReps K s I where
  c i := ⟨_,h.left (R.c i).prop⟩
  cover := h.cover R
  unique := h.unique R

theorem preserves (h : PositiveStep N K K s) (R : OrdinaryReps N s I) (hx : Fixed r K x) :
    Fixed r K (positiveSum r R x) := by
  intro k
  obtain ⟨e,v,he⟩ := h.permute R k
  rw [positiveSum,LinearMap.sum_apply,map_sum]
  refine Fintype.sum_equiv e _ _ (fun i ↦ ?_)
  have hh : k.val * R.line i = R.line (e i) * (v i).val := he i
  rw [← Module.End.mul_apply,← map_mul,hh,map_mul,Module.End.mul_apply,hx]

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.UpperUnipotentOrdinaryLevel
section





/-! # Upper unipotent congruence levels and the leading diagonal translations -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

abbrev standard (v : Place K) (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  UpperPoints.atPrime v ι 1

/-- Invertible integral matrices that are upper unipotent modulo v^b. -/
def iw (v : Place K) (ι : Type u) [Fintype ι] [LinearOrder ι] (b : ℕ) :
    Subgroup (GL ι (panel v).F) :=
  matrixLevel (panel v) b (fun _ : ι ↦ ⊥)

def width (v : Place K) (j : ι) := ((standard v ι).e j).val + 1

def leading (v : Place K) (j : ι) := (standard v ι).t (width v j)

def powers (v : Place K) (j i : ι) : ℕ := if ((standard v ι).e i).val < width v j then 1 else 0

theorem read (v : Place K) (j i : ι) :
    ((standard v ι).d (width v j)).d i = (panel v).π ^ powers v j i := by
  change (if ((standard v ι).e i).val < width v j then (panel v).π else 1) = _
  unfold powers
  split <;> simp

theorem gap (v : Place K) (j i k : ι) (h : i < k) :
    powers v j k + 0 ≤ powers v j i := by
  have h' := (standard v ι).e.strictMono h
  unfold powers
  split_ifs <;> omega

theorem contract (v : Place K) (j : ι) :
    Contracts (standard v ι).N (leading v j) :=
  TriangularLevel.positive _ (panel v).integral (panel v).nonzero (read v j) (gap v j)
    (standard v ι).small

theorem step (v : Place K) (j : ι) (hb : 0 < b) :
    PositiveStep (standard v ι).N (iw v ι b) (iw v ι b) (leading v j) := by
  have h := ordinary (P:=panel v) (ι:=ι) (S:=fun _ ↦ ⊥) hb
  exact TriangularLevel.step _ (panel v).integral (panel v).nonzero (read v j) (gap v j)
    h.triangular h.triangular (fun a ↦ (h.level a).mp) (fun a ↦ (h.level a).mpr)

theorem pair (v : Place K) (i j : ι) :
    leading v i * leading v j = leading v j * leading v i := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  unfold leading
  rw [((standard v ι).d (width v i)).read,((standard v ι).d (width v j)).read,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ ↦ mul_comm _ _)

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.CommutingOrdinaryOperators
section


/-! # Commutation of the local ordinary operators for every positive depth -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

def reps (v : Place K) (j : ι) : OrdinaryReps (standard v ι).N (leading v j)
    ((standard v ι).lists (width v j)).I :=
  (((standard v ι).lists _).pos (Nat.succ_pos ((standard v ι).e j).val)).choose

def op (r : GL ι (panel v).F →* Module.End F W) (j : ι) :
    Module.End F W :=
  positiveSum r (reps v j)

theorem double_coset (hb : 0 < b) (r : GL ι (panel v).F →* Module.End F W)
    (j : ι) :
    ∃ (A : Type u) (_ : Fintype A) (R : OrdinaryReps (iw v ι b) (leading v j) A),
      op r j = positiveSum r R :=
  ⟨_,inferInstance,atLevel (step v j hb) (reps v j),rfl⟩

theorem arbitrary_cosets [Fintype I] (hb : 0 < b) (hx : Fixed r (iw v ι b) x)
    {j : ι} (R : OrdinaryReps (iw v ι b) (leading v j) I) :
    op r j x = positiveSum r R x :=
  sum_eq (atLevel (step v j hb) (reps v j)) R hx

theorem fixed_op (hb : 0 < b) (hx : Fixed r (iw v ι b) x) (i : ι) :
    Fixed r (iw v ι b) (op r i x) :=
  preserves (step v i hb) (reps v i) hx

theorem commute_op (hb : 0 < b) (hx : Fixed r (iw v ι b) x) (i j : ι) :
    op r i (op r j x) = op r j (op r i x) :=
  commute (reps v i) (reps v j) (contract v i) (contract v j) (pair v i j)
    (fun g ↦ hx ⟨g.val,(step v i hb).left g.prop⟩)

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.OrdinaryPartAndEigenlines
section


/-! # Ordinarity as a unit eigenline in weight zero -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

/-- A nonzero finite dimensional stable space in the level invariants,
all of whose Hecke eigenvalues satisfy the specified unit test. -/
def Part (r : GL ι (panel v).F →* Module.End F W) (b : ℕ) (unit : F → Prop) : Prop :=
  ∃ Y : Submodule F W, FiniteDimensional F Y ∧ Y ≠ ⊥ ∧
    (∀ x ∈ Y, Fixed r (iw v ι b) x) ∧ Invariant (op r) Y ∧
    ∀ j, ∀ x ∈ Y, x ≠ 0 → ∀ a : F, op r j x = a • x → unit a

def Eigen (r : GL ι (panel v).F →* Module.End F W) (b : ℕ) (unit : F → Prop) : Prop :=
  ∃ x : W, x ≠ 0 ∧ Fixed r (iw v ι b) x ∧
    ∀ j, ∃ a : F, unit a ∧ op r j x = a • x

variable {unit : F → Prop}

theorem Part.eigen [IsAlgClosed F] (hb : 0 < b) (h : Part r b unit) : Eigen r b unit := by
  obtain ⟨Y,hf,hn,hi,hs,hu⟩ := h
  have hc : Commuting (op r) Y := fun i j x hx ↦ commute_op hb (hi x hx) i j
  obtain ⟨x,hx,hne,he⟩ := joint Finset.univ Y hn hs hc
  refine ⟨x,hne,hi _ hx,fun j ↦ ?_⟩
  obtain ⟨a,ha⟩ := he j (Finset.mem_univ j)
  exact ⟨a,hu j x hx hne a ha,ha⟩

theorem Eigen.part (h : Eigen r b unit) : Part r b unit := by
  obtain ⟨x,hx,hi,he⟩ := h
  let Y := Submodule.span F ({x} : Set W)
  have hY : x ∈ Y := Submodule.subset_span rfl
  have ht (i) (y : W) (hy : y ∈ Y) : ∃ a : F, unit a ∧ op r i y = a • y := by
    obtain ⟨a,ha,hf⟩ := he i
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a,ha,by rw [map_smul,hf,smul_comm]⟩
  refine ⟨Y,inferInstance,(Submodule.ne_bot_iff _).mpr ⟨x,hY,hx⟩,?_,?_,?_⟩
  · intro y hy g
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,hi g]
  · intro i y hy
    obtain ⟨a,_,ha⟩ := ht i y hy
    rw [ha]
    exact Y.smul_mem _ hy
  · intro i y hy hn a he
    obtain ⟨t,hu,ht⟩ := ht i y hy
    exact (smul_left_injective F hn (ht.symm.trans he)) ▸ hu

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.HeckeTranslationOnKernelInvariants
section



/-! # Double cosets preserve kernel invariants -/
noncomputable section
namespace BUFM.Jacquet
open Module Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F W B : Type u} [Group G] [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] {r : G →* Module.End F W} {b : B →ₗ[F] W}
    {s t : G} {N H : Subgroup G} {n : ℕ}

namespace Retained
variable {P : W → Prop}

open Control.Common PositiveBG.SinglePlace.OrdinaryOperators

theorem stays_fixed {D : Type u} [CommGroup D] {χ : N →* D} {I : Type u} [Fintype I]
    (R : OrdinaryReps (kernelGroup χ) s I) {v : W} (h : FixedKernel χ r v) :
    FixedKernel χ r (positiveSum r R v) := by
  have step : PositiveStep (kernelGroup χ) (kernelGroup χ) (kernelGroup χ) s :=
    ⟨le_rfl,le_rfl,fun a ↦ ⟨a,1,by simp⟩,fun _ b _ ↦ b.property⟩
  have hv : Fixed r (kernelGroup χ) v := by
    intro g
    obtain ⟨a,ha,he⟩ := g.property
    rw [← he]
    exact h a ha
  intro a ha
  exact preserves step R hv ⟨a.val,a,ha,rfl⟩

end Retained
end BUFM.Jacquet

end
end


-- Positive.ExcludingANonunitEigenvalueOnAStableSubspace
section


/-! # Excluding nonunit eigenvalues on an invariant vector space -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

def Ordinary (T : I → Module.End F W) (unit : F → Prop) (Y : Submodule F W) : Prop :=
  Invariant T Y ∧ ∀ j, ∀ x ∈ Y, x ≠ 0 → ∀ a, T j x = a • x → unit a

def shifted (T : I → Module.End F W) (j : I) (a : F) : Module.End F W :=
  T j - a • LinearMap.id

theorem shift_invariant (h : Invariant T Y) (j : I) (a : F) :
    ∀ x ∈ Y, shifted T j a x ∈ Y :=
  fun x hx ↦ Y.sub_mem (h j x hx) (Y.smul_mem a hx)

theorem Ordinary.injective (h : Ordinary T unit Y) (j : I) {a : F} (ha : ¬ unit a) :
    Function.Injective ((shifted T j a).restrict (shift_invariant h.1 j a)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  have he : T j x.val - a • x.val = 0 := congrArg Subtype.val hx
  exact ha (h.2 j x.val x.prop (fun hz ↦ hne (Subtype.ext hz)) a (sub_eq_zero.mp he))

theorem Ordinary.preimage [FiniteDimensional F Y] (h : Ordinary T unit Y)
    (j : I) {a : F} (ha : ¬ unit a) (x : W) (hx : x ∈ Y) :
    ∃ y ∈ Y, shifted T j a y = x := by
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (h.injective j ha) (⟨x,hx⟩ : Y)
  exact ⟨z.val,z.prop,congrArg Subtype.val hz⟩

end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.TheSumOfTwoOrdinarySpacesIsOrdinary
section


/-! # Stability of ordinary subspaces under finite sums -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

variable {Z : Submodule F W}

theorem sum_invariant (h : Invariant T Y) (k : Invariant T Z) : Invariant T (Y ⊔ Z) := by
  intro i x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,h i _ hy,_,k i _ hz,(map_add _ _ _).symm⟩

theorem Ordinary.sup [FiniteDimensional F Y] [FiniteDimensional F Z]
    (h : Ordinary T unit Y) (k : Ordinary T unit Z) : Ordinary T unit (Y ⊔ Z) := by
  have hu := sum_invariant h.1 k.1
  refine ⟨hu,?_⟩
  intro j x hx hn a he
  by_contra ha
  let f := (shifted T j a).restrict (shift_invariant hu j a)
  have hf : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨y',hy',ey⟩ := h.preimage j ha y hy
    obtain ⟨z',hz',ez⟩ := k.preimage j ha z hz
    refine ⟨⟨y'+z',Submodule.mem_sup.mpr ⟨_,hy',_,hz',rfl⟩⟩,Subtype.ext ?_⟩
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ey ez)
  have hz : f ⟨x,hx⟩ = f 0 := by
    rw [map_zero]
    exact Subtype.ext (sub_eq_zero.mpr he)
  exact hn (congrArg Subtype.val (LinearMap.injective_iff_surjective.mpr hf hz))

end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.TheUniqueLargestOrdinaryPartOfALevel
section


/-! # The greatest ordinary subspace at a finite dimensional level -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

def spaces (T : I → Module.End F W) (unit : F → Prop) (J : Submodule F W) :=
  {Y : Submodule F W | Y ≤ J ∧ Ordinary T unit Y}

theorem bottom (T : I → Module.End F W) (unit : F → Prop) (J : Submodule F W) :
    ⊥ ∈ spaces T unit J := by
  refine ⟨bot_le,?_,?_⟩
  · intro j x hx
    rw [Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact zero_mem _
  intro _ _ hx hn
  exact (hn ((Submodule.mem_bot F).mp hx)).elim

theorem greatest (T : I → Module.End F W) (unit : F → Prop)
    (J : Submodule F W) [FiniteDimensional F J] :
    IsGreatest (spaces T unit J) (sSup (spaces T unit J)) := by
  let φ (d : ℕ) := ∃ Y ∈ spaces T unit J, finrank F Y = d
  have hφ : φ 0 := ⟨⊥,bottom T unit J,finrank_bot F W⟩
  obtain ⟨Z,hZ,hd⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank F J)) hφ
  haveI := Submodule.finiteDimensional_of_le hZ.1
  have hz : IsGreatest (spaces T unit J) Z := by
    refine ⟨hZ,?_⟩
    intro Y hY
    haveI := Submodule.finiteDimensional_of_le hY.1
    have hu : Z ⊔ Y ≤ J := sup_le hZ.1 hY.1
    have he := Nat.le_findGreatest (P:=φ) (Submodule.finrank_mono hu)
      ⟨_,⟨hu,hZ.2.sup hY.2⟩,rfl⟩
    rw [← hd] at he
    exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_le le_sup_left he).symm
  rwa [hz.csSup_eq]

end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.FiniteDimensionalInvariantsOfAnEquivariantQuotient
section




/-! # Finite dimensional invariants pass to an equivariant quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

variable {G V : Type u} [Group G] [AddCommGroup V] [Module F V]
    {r : G →* Module.End F V} {s : G →* Module.End F W}
    {U K B : Subgroup G}

theorem finite_quotient [CharZero F] (hr : Smooth r) [FiniteDimensional F (FixSpace r)]
    (f : V →ₗ[F] W) (hf : Function.Surjective f)
    (he : ∀ g x, f (r g x) = s g (f x)) :
    FiniteDimensional F (FixSpace s) := by
  let a := fun _ : PUnit.{u+1} ↦ f
  have h : Generated a := by
    refine eq_top_iff.mpr ?_
    intro y _
    obtain ⟨x,rfl⟩ := hf y
    exact Submodule.subset_span ⟨PUnit.unit,x,rfl⟩
  have hs : FixSpace s ≤ (FixSpace r).map f := by
    rw [← generates_fixed hr h (fun _ ↦ he)]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  exact Submodule.finiteDimensional_of_le hs

end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.FiniteDimensionalInvariantsOfAPrincipalSeries
section



/-! # Finite dimensionality of the fixed space of a principal series -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

variable {G V : Type u} [Group G] [AddCommGroup V] [Module F V]
    {r : G →* Module.End F V} {s : G →* Module.End F W}
    {U K B : Subgroup G}


variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_series (η : B →* F) (hk : IsCompact (K : Set G))
    (hu : IsOpen (U : Set G)) (hb : FactorsThrough B K) :
    FiniteDimensional F (FixSpace ((Series.action η).comp U.subtype)) := by
  obtain ⟨_,_,⟨a⟩⟩ := Series.coordinates η hb hk hu
  haveI : FiniteDimensional F (Series.atLevel η U) :=
    FiniteDimensional.of_injective a.E.toLinearMap a.E.injective
  let l : FixSpace ((Series.action η).comp U.subtype) →ₗ[F] Series.atLevel η U :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.prop.1, fun g y ↦
        congrFun (congrArg Subtype.val (x.prop g)) y⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective l
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : Series.atLevel η U ↦ y.val) h)))


end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.FiniteDimensionalInvariantsOfASubquotientOfAPrincipalSeries
section



/-! # Admissibility of the principal series subquotients used at ordinary places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}


namespace Largest
open scoped Classical
variable {J : Submodule F W} {unit : F → Prop}

variable {G V : Type u} [Group G] [AddCommGroup V] [Module F V]
    {r : G →* Module.End F V} {s : G →* Module.End F W}
    {U K B : Subgroup G}


theorem finite_sub [FiniteDimensional F (FixSpace r)]
    (D : Submodule F V) (h : Preserved r D) :
    FiniteDimensional F (FixSpace h.subaction) := by
  let a : FixSpace h.subaction →ₗ[F] FixSpace r :=
    { toFun := fun x ↦ ⟨x.val.val, fun g ↦ congrArg (fun y : D ↦ y.val) (x.prop g)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective a (fun _ _ e ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : FixSpace r ↦ z.val) e)))

theorem finite_restriction [CharZero F] (U : Subgroup G) (hr : Smooth (r.comp U.subtype))
    [FiniteDimensional F (FixSpace (r.comp U.subtype))]
    (D : Submodule F V) (h : Preserved r D)
    (f : D →ₗ[F] W) (hf : Function.Surjective f)
    (he : ∀ g x, f (h.subaction g x) = s g (f x)) :
    FiniteDimensional F (FixSpace (s.comp U.subtype)) := by
  have hU : Preserved (r.comp U.subtype) D := fun g ↦ h g.val
  haveI := finite_sub D hU
  exact finite_quotient (r := hU.subaction)
    (smooth_sub hr D.subtype D.subtype_injective (fun _ _ ↦ rfl)) f hf (fun g ↦ he g.val)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_subquotient [CharZero F] (η : B →* F) (hk : IsCompact (K : Set G))
    (hu : IsOpen (U : Set G)) (hul : U ≤ K) (hb : FactorsThrough B K)
    (D : Submodule F (induced η)) (h : Preserved (Series.action η) D)
    (f : D →ₗ[F] W) (hf : Function.Surjective f)
    (he : ∀ g x, f (h.subaction g x) = s g (f x)) :
    FiniteDimensional F (FixSpace (s.comp U.subtype)) := by
  have hc : IsCompact (U : Set G) := hk.of_isClosed_subset (U.isClosed_of_isOpen hu) hul
  haveI := finite_series η hk hu hb
  exact finite_restriction (r := Series.action η) U (compact_smooth η hc) D h f hf he


end Largest
end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end
