import Positive.VisibleOrdinary
import Positive.LocalOrbit
import BUFM.PositiveProduct
import Positive.CompactCosets
import Positive.LocalProducts
import BUFM.LevelCover
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import BUFM.DeepStabilizers
import Positive.SliceModel
import BUFM.FiniteFamilies
import BUFM.AbsoluteCM
import BUFM.AdicSubgroup


-- Positive.PositiveFactors
section




/-! # Every fundamental translation acts invertibly on the ordinary lattice -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open PositiveStep
variable {G : Type u} [Group G] [MulAction G A] {N K : Subgroup G} {s : G}
    {U : J → Module.End O (X → O)} {t : J → G}

def Representatives.Separate (R : Representatives A I) (G : Type u) [Group G]
    [MulAction G A] :=
  ∀ i j k (g : G) (a : A), (R.good i j).move k (g • a) = g • (R.good i j).move k a

theorem Formulas.factors (h : Formulas R P H) (hg : R.Separate G) (hn : P.Fixed N)
    (hd : Translation N s P.π H.D)
    (hu : ∀ i, Translation N (t i) P.π (U i))
    (hs : ∀ i, Commute (t i) s) (ht : ∀ i j, Commute (t i) (t j))
    (hc : ∀ i, ∃ (r : G) (V : Module.End O (X → O)), t i * r = s ∧ Translation N r P.π V) :
    Cover.FactorsOf H U := by
  have h₀ := fun v a ↦ hn a v
  refine ⟨fun i ↦ ⟨fun x ↦ LinearMap.congr_fun
    ((hu i).commutes hd P.onto h₀ (hs i).eq) x,?_⟩,
    fun i j x ↦ LinearMap.congr_fun ((hu i).commutes (hu j) P.onto h₀ (ht i j).eq) x,?_⟩
  · intro z l
    obtain ⟨_,I₀,f₀,Q,hQ⟩ := hu i
    have hv : Formula (translation A Q) P (U i) := hQ
    exact hv.commute (h.spherical z l) fun a b c ↦ congrArg P.π (hg z l b _ c)
  intro i x
  obtain ⟨r,V,hr,hv⟩ := hc i
  have hw := (hu i).product hv
  rw [hr] at hw
  obtain ⟨_,I₀,f₀,Q,hQ⟩ := hw
  obtain ⟨_,I₁,f₁,S,hS⟩ := hd
  exact ⟨V x,LinearMap.congr_fun (hQ.eq hS P.onto h₀) x⟩
end Adeles


end BUFM.Control

end
end


-- Positive.TranslationsAtLevel
section




/-! # Translations from a compact open level with a unipotent decomposition -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open PositiveStep
variable {G : Type u} [Group G] [MulAction G A] {N K : Subgroup G} {s : G}
    {U : J → Module.End O (X → O)} {t : J → G}

def RightLevel (P : Level A X) (K : Subgroup G) := P.Fixed K ∧ P.Orbit P K

theorem RightLevel.restrict (h : RightLevel P K) (hle : N ≤ K) : P.Fixed N :=
  fun a n ↦ h.1 a ⟨_,hle n.prop⟩

theorem RightLevel.translate (O : Type u) [CommRing O] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : RightLevel P K) (hk : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) (hc : Contracts N s) (hs : PositiveStep N K K s) :
    ∃ B : Module.End O (X → O), Translation N s P.π B := by
  letI := (hs.finite_cosets hk ho).fintype
  let T := translation A hs.cosetReps
  have hm : Matched T P P := translation_match _ hs h.2 h.1
  exact ⟨T.op P,hc,_,inferInstance,hs.cosetReps,hm.formula⟩

theorem RightLevel.spherical {J : Type u} [Fintype J] (h : RightLevel P K)
    (q : OrdinaryReps K s J) : Matched (translation A q) P P :=
  translation_match _ (steady_step _ _) h.2 h.1
end Adeles


end BUFM.Control

end
end


-- Positive.FundamentalFactors
section


/-! # The ordinary comparison with all positive factors, including determinant translations -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open PositiveStep
variable {G : Type u} [Group G] [MulAction G A] {N K : Subgroup G} {s : G}
    {U : J → Module.End O (X → O)} {t : J → G}

def PositiveAt (N K : Subgroup G) (s : G) : Prop :=
  Contracts N s ∧ PositiveStep N K K s

structure Fundamental (N K : Subgroup G) (s : G) (t : J → G) : Prop where
  first : PositiveAt N K s
  each : ∀ i, PositiveAt N K (t i)
  same : ∀ i j, Commute (t i) (t j)
  strict : ∀ i, Commute (t i) s
  difference : ∀ i, PositiveAt N K ((t i)⁻¹ * s)

theorem Fundamental.operators [TopologicalSpace G] [IsTopologicalGroup G]
    (B : Fundamental N K s t) (h : RightLevel P K)
    (hk : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (ha : Formulas R P H) (hg : R.Separate G) (hd : Translation N s P.π H.D) :
    ∃ U : J → Module.End O (X → O), Cover.FactorsOf H U ∧
      ∀ i, Translation N (t i) P.π (U i) := by
  choose U hu using fun i ↦ h.translate O hk ho (B.each i).1 (B.each i).2
  refine ⟨U,ha.factors hg (h.restrict B.first.2.left) hd hu B.strict B.same ?_,hu⟩
  intro i
  obtain ⟨r,hr⟩ := h.translate O hk ho (B.difference i).1 (B.difference i).2
  exact ⟨_,r,mul_inv_cancel_left _ _,hr⟩
end Adeles


end BUFM.Control

end
end


-- Positive.QuotientPoints
section


/-! # The finite levels as quotients by the compact subgroups -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

variable {G H : Type u} [Group G] [Group H] [MulAction G A] [MulAction H A]

open MulAction

def Level.By (P : Level A X) (H : Type u) [Group H] [MulAction H A] :=
  ∀ a b, P.π a = P.π b ↔ ∃ h : H, h • a = b

def cosets (A H : Type u) [Group H] [MulAction H A] : Level A (orbitRel.Quotient H A) :=
  ⟨Quotient.mk _,Quotient.mk_surjective⟩

theorem cosets_by (A H : Type u) [Group H] [MulAction H A] : (cosets A H).By H := by
  intro a b
  change Quotient.mk (orbitRel H A) a = Quotient.mk _ b ↔ _
  rw [eq_comm,Quotient.eq,orbitRel_apply]
  rfl

theorem Level.By.same (h : P.By H) (k : H) (a : A) : P.π (k • a) = P.π a :=
  ((h _ _).mpr ⟨k,rfl⟩).symm

theorem Level.factors (P : Level A X) (Q : Level A Y)
    (h : ∀ a b, Q.π a = Q.π b → P.π a = P.π b) : P.Compatible Q (P.π ∘ Q.sectionAt) :=
  fun a ↦ h _ a (Q.at_point _)

theorem Level.By.forget (h : P.By H) (k : Q.By G)
    (m : G → H) (e : ∀ g (a : A), m g • a = g • a) : P.Compatible Q (P.π ∘ Q.sectionAt) := by
  apply P.factors
  intro a b he
  obtain ⟨g,rfl⟩ := (k _ _).mp he
  exact (h _ _).mpr ⟨m g,e g a⟩
end Adeles


end BUFM.Control

end
end


-- Positive.QuotientAction
section


/-! # Constructing the induced action on any quotient of a point set -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

variable {G H : Type u} [Group G] [Group H] [MulAction G A] [MulAction H A]

structure Descends (P : Level A X) (G : Type u) [Group G] [MulAction G A] : Prop where
  respects : ∀ (g : G) a b, P.π a = P.π b → P.π (g • a) = P.π (g • b)

variable {Δ : Type u} [Group Δ]
namespace Descends

theorem independent [SMulCommClass G H A] (h : P.By H) : Descends P G := by
  constructor
  intro g a b he
  obtain ⟨k,rfl⟩ := (h _ _).mp he
  rw [smul_comm,h.same]

theorem factor (h : Descends P G) (χ : G →* Δ) (hs : Function.Surjective χ)
    (hk : ∀ g ∈ χ.ker, ∀ a, P.π (g • a) = P.π a) :
    ∃ _ : MulAction Δ X, ∀ (g : G) a, χ g • P.π a = P.π (g • a) := by
  let m := fun (d : Δ) x ↦ P.π ((hs d).choose • P.sectionAt x)
  have he (g : G) a : m (χ g) (P.π a) = P.π (g • a) := by
    let u := (hs (χ g)).choose
    have hu : u*g⁻¹ ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,show χ u = χ g from (hs _).choose_spec,mul_inv_cancel]
    refine (h.respects u _ _ (P.at_point _)).trans ?_
    have ht := hk _ hu (g • a)
    rwa [mul_smul,inv_smul_smul] at ht
  let a₀ : MulAction Δ X := {
    smul := m
    one_smul := by
      intro x
      obtain ⟨a,rfl⟩ := P.onto x
      change m 1 _ = _
      rw [← map_one χ,he,one_smul]
    mul_smul := by
      intro d e x
      obtain ⟨g,rfl⟩ := hs d
      obtain ⟨k,rfl⟩ := hs e
      obtain ⟨a,rfl⟩ := P.onto x
      change m (χ g * χ k) _ = m _ (m _ _)
      rw [← map_mul,he (g*k) a,he k a,he g,mul_smul] }
  exact ⟨a₀,he⟩

theorem action (h : Descends P G) :
    ∃ _ : MulAction G X, ∀ (g : G) a, g • P.π a = P.π (g • a) := by
  apply h.factor (MonoidHom.id G) Function.surjective_id
  intro g hg a
  have : g = 1 := hg
  rw [this,one_smul]

end Descends
end Adeles


end BUFM.Control

end
end


-- Positive.KernelLevel
section



/-! # Keeping and forgetting a finite diagonal quotient -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

variable {G H : Type u} [Group G] [Group H] [MulAction G A] [MulAction H A]

variable {Δ D : Type u} [CommGroup Δ] [CommGroup D] {χ : G →* D}

def Kernel (P : Level A X) (χ : G →* D) :=
  ∀ a b, P.π a = P.π b ↔ ∃ g : G, χ g = 1 ∧ g • a = b

theorem Kernel.of_by (h : P.By χ.ker) : Kernel P χ := by
  intro a b
  rw [h]
  exact ⟨fun ⟨g,hg⟩ ↦ ⟨g.val,g.prop,hg⟩,fun ⟨g,hg,hb⟩ ↦ ⟨⟨g,hg⟩,hb⟩⟩

theorem Kernel.action (h : Kernel P χ) (hs : Function.Surjective χ) :
    ∃ _ : MulAction D X, ∀ (g : G) a, χ g • P.π a = P.π (g • a) := by
  have hd : Descends P G := by
    constructor
    intro g a b he
    obtain ⟨k,hk,rfl⟩ := (h _ _).mp he
    refine (h _ _).mpr ⟨g*k*g⁻¹,?_,?_⟩
    · rw [map_mul,map_mul,hk,map_inv,mul_one,mul_inv_cancel]
    · rw [mul_smul,inv_smul_smul,mul_smul]
  exact hd.factor χ hs fun g hg a ↦ ((h a _).mpr ⟨g,hg,rfl⟩).symm

variable [MulAction D Y]
def Realizes (Q : Level A Y) (χ : G →* D) := ∀ (g : G) a, χ g • Q.π a = Q.π (g • a)

theorem Kernel.fibre (h : P.By G) (e : Realizes Q χ) (hs : Function.Surjective χ)
    (hf : P.Compatible Q f) (u v : Y) : f u = f v ↔ ∃ d : D, d • u = v := by
  obtain ⟨a,rfl⟩ := Q.onto u
  obtain ⟨b,rfl⟩ := Q.onto v
  rw [hf,hf,h]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,e g a⟩
  rintro ⟨d,hd⟩
  obtain ⟨g,rfl⟩ := hs d
  rw [e] at hd
  have he := congrArg f hd
  rw [hf,hf] at he
  exact (h a b).mp ((h.same g a).symm.trans he)

omit [MulAction D Y] in
theorem Kernel.forget (h : P.By G) (k : Kernel Q χ) : P.Compatible Q (P.π ∘ Q.sectionAt) := by
  apply P.factors
  intro a b he
  obtain ⟨g,_,hg⟩ := (k _ _).mp he
  exact (h _ _).mpr ⟨g,hg⟩
end Adeles


end BUFM.Control

end
end


-- Positive.ArithmeticStabilizer
section



/-! # Finiteness and local faithfulness of the arithmetic stabilizer -/
noncomputable section
namespace BUFM.Control
open Module IsLocalRing MulAction
universe u v w
set_option maxHeartbeats 1200000




namespace Adeles
variable {H : Type u} [Group H] {Γ U : Subgroup H}

/-- Inverting an adelic representative identifies the right action
on the left quotient with the left action on the right quotient. -/
theorem rational_element (a : H)
    (g : stabilizer U (QuotientGroup.mk (s := Γ) a)) : a⁻¹ * g.val.val * a ∈ Γ := by
  have he : QuotientGroup.mk (s := Γ) a = QuotientGroup.mk (g.val.val * a) :=
    (mem_stabilizer_iff.mp g.prop).symm
  rw [mul_assoc]
  exact QuotientGroup.eq.mp he

theorem finite_stabilizer [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [DiscreteTopology Γ] (hu : IsCompact (U : Set H)) (x : H ⧸ Γ) : Finite (stabilizer U x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  let S := (fun g : H ↦ a⁻¹ * g * a) '' (U : Set H)
  have hS : IsCompact S :=
    hu.image ((continuous_const.mul continuous_id).mul continuous_const)
  have ht : (Subtype.val ⁻¹' S : Set Γ).Finite :=
    (Subgroup.isClosed_of_discrete.isClosedEmbedding_subtypeVal.isCompact_preimage hS).finite_of_discrete
  let B : Set Γ := Subtype.val ⁻¹' S
  haveI : Finite B := Set.finite_coe_iff.mpr ht
  let f : stabilizer U (QuotientGroup.mk (s := Γ) a) → B :=
    fun g ↦ ⟨⟨_,rational_element a g⟩,g.val.val,g.val.prop,rfl⟩
  apply Finite.of_injective f
  intro g k he
  have h : a⁻¹ * g.val.val * a = a⁻¹ * k.val.val * a :=
    congrArg (fun y : B ↦ y.val.val) he
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h)))

theorem faithful_stabilizer {L M : Type u} [Group L] [Monoid M] (v : H →* L) (s : U →* M)
    (hv : ∀ g ∈ Γ, v g = 1 → g = 1) (hs : ∀ g : U, s g = 1 → v g.val = 1)
    (x : H ⧸ Γ) : Function.Injective (s.comp (stabilizer U x).subtype) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have he (g : stabilizer U (QuotientGroup.mk (s := Γ) a)) (h : s g.val = 1) :
      g = 1 := by
    have e := hv _ (rational_element a g) (by
      rw [map_mul,map_mul,map_inv,hs _ h,mul_one,inv_mul_cancel])
    apply Subtype.ext
    apply Subtype.ext
    change g.val.val = 1
    apply mul_left_cancel (a := a⁻¹)
    apply mul_right_cancel (b := a)
    rw [e,mul_one,inv_mul_cancel]
  intro g k h
  have e : s g.val = s k.val := h
  have hh := he (g⁻¹ * k) (by
    rw [Subgroup.coe_mul,map_mul,← e,← map_mul,Subgroup.coe_inv,inv_mul_cancel,map_one])
  exact (inv_mul_eq_one.mp hh)
end Adeles


end BUFM.Control

end
end


-- Positive.KernelCover
section


/-! # Recovering the equivariant cover without a choice of Hecke operators -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

variable {G H : Type u} [Group G] [Group H] [MulAction G A] [MulAction H A]

variable {Δ D : Type u} [CommGroup Δ] [CommGroup D] {χ : G →* D}

variable [MulAction D Y] [MulAction Δ X] [MulAction Δ Y]

def Parallel (P : Level A X) (Q : Level A Y) (G Δ : Type u) [Group G] [MulAction G A]
    [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y] :=
  ∀ d : Δ, ∃ m : A → A, (∀ a, P.π (m a) = d • P.π a) ∧
    (∀ a, Q.π (m a) = d • Q.π a) ∧ ∀ g : G, ∀ a, m (g • a) = g • m a

theorem Kernel.cover (h : P.By G) (k : Kernel Q χ) (e : Realizes Q χ) (hs : Function.Surjective χ)
    (fr : Free D Y) (hp : Parallel P Q G Δ) :
    ∃ C : Cover Δ D X Y, P.Compatible Q C.π := by
  let m := P.π ∘ Q.sectionAt
  have hc : P.Compatible Q m := Kernel.forget h k
  refine ⟨⟨m,Q.π ∘ P.sectionAt,?_,Kernel.fibre h e hs hc,fr,?_,?_⟩,hc⟩
  · intro x
    exact (hc _).trans (P.at_point _)
  · intro d y
    obtain ⟨a,rfl⟩ := Q.onto y
    obtain ⟨v,hv,hq,_⟩ := hp d
    rw [← hq,hc,hc,hv]
  intro d c y
  obtain ⟨a,rfl⟩ := Q.onto y
  obtain ⟨v,_,hq,hv⟩ := hp d
  obtain ⟨g,rfl⟩ := hs c
  rw [e,← hq,← hq,e,hv]

omit [MulAction D Y] in
theorem Parallel.of_realizes {ψ : H →* Δ} (hp : Realizes P ψ) (hq : Realizes Q ψ)
    (hs : Function.Surjective ψ) [SMulCommClass H G A] : Parallel P Q G Δ := by
  intro d
  obtain ⟨u,rfl⟩ := hs d
  exact ⟨fun a ↦ u • a,fun a ↦ (hp u a).symm,fun a ↦ (hq u a).symm,
    fun g a ↦ smul_comm u g a⟩
end Adeles


end BUFM.Control

end
end


-- Positive.FibreStabilizer
section


/-! # Projecting stabilizers through an orbit quotient -/
noncomputable section
namespace BUFM.Control.Adeles
open MulAction IsLocalRing
universe u v w
set_option maxHeartbeats 440000

variable {G D M A : Type u} [Group G] [Group D] [MulAction G A] [MulAction D M]
    {r : G →* D} {P : Level A M}


structure Factor (P : Level A M) (r : G →* D) : Prop where
  away : P.By r.ker
  equiv : ∀ g a, P.π (g • a) = r g • P.π a
  onto : Function.Surjective r

namespace Factor
variable (e : Factor P r)

def stabilizers (e : Factor P r) (a : A) :
    stabilizer G a →* stabilizer D (P.π a) where
  toFun g := ⟨r g.val,mem_stabilizer_iff.mpr
    ((e.equiv g.val a).symm.trans (congrArg P.π (mem_stabilizer_iff.mp g.prop)))⟩
  map_one' := Subtype.ext (map_one r)
  map_mul' g h := Subtype.ext (map_mul r g.val h.val)

theorem onto_stabilizer (a : A) : Function.Surjective (e.stabilizers a) := by
  intro x
  obtain ⟨g,hg⟩ := e.onto x.val
  have q : P.π (g • a) = P.π a := by
    rw [e.equiv,hg]
    exact mem_stabilizer_iff.mp x.prop
  obtain ⟨k,hk⟩ := (e.away _ _).mp q
  refine ⟨⟨k.val*g,mem_stabilizer_iff.mpr (by rw [mul_smul];exact hk)⟩,Subtype.ext ?_⟩
  change r (k.val*g) = x.val
  rw [map_mul,show r k.val = 1 from k.prop,one_mul,hg]

theorem faithful (a : A) (hi : Function.Injective (r.comp (stabilizer G a).subtype)) :
    Function.Injective (e.stabilizers a) :=
  fun _ _ h ↦ hi (congrArg Subtype.val h)

def equivalence (a : A) (hi : Function.Injective (r.comp (stabilizer G a).subtype)) :
    stabilizer G a ≃* stabilizer D (P.π a) :=
  MulEquiv.ofBijective (e.stabilizers a) ⟨e.faithful a hi,e.onto_stabilizer a⟩

end Factor

end BUFM.Control.Adeles

end
end


-- Positive.AdelicFiniteness
section


/-! # Compactness and open level imply the finiteness of the double quotient -/
noncomputable section
namespace BUFM.Control
open Module IsLocalRing MulAction
universe u v w
set_option maxHeartbeats 1200000




namespace Adeles
variable {H : Type u} [Group H] {Γ U : Subgroup H}

open Set
variable {X : Type u} {P : Level (H ⧸ Γ) X}
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace (H ⧸ Γ)]

theorem finite_level (hu : IsOpen (U : Set H))
    (hf : ∀ (u : U) a, P.π (u • a) = P.π a) : Finite X := by
  let B (a : H) := QuotientGroup.mk (s := Γ) '' ((fun g ↦ g*a) '' (U : Set H))
  have hop (a : H) : IsOpen (B a) := QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_right _ _ hu)
  have hc : Set.univ ⊆ ⋃ a, B a := by
    intro x _
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨a,a,⟨1,U.one_mem,one_mul _⟩,rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B hop hc
  apply finite_univ_iff.mp
  refine (s.finite_toSet.image (P.π ∘ QuotientGroup.mk (s := Γ))).subset ?_
  intro x _
  obtain ⟨z,rfl⟩ := P.onto x
  obtain ⟨a,ha,_,⟨g,hg,rfl⟩,rfl⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  exact ⟨a,ha,(hf ⟨g,hg⟩ (QuotientGroup.mk (s := Γ) a)).symm⟩

theorem finite_double_cosets (hu : IsOpen (U : Set H)) (h : P.By U) : Finite X :=
  finite_level hu h.same
end Adeles


end BUFM.Control

end
end


-- Positive.CompactProjection
section



/-! # Faithful integral matrices on the projected stabilizers -/
noncomputable section
namespace BUFM.Control.Adeles
open MulAction IsLocalRing
universe u v w
set_option maxHeartbeats 440000

variable {G D M A : Type u} [Group G] [Group D] [MulAction G A] [MulAction D M]
    {r : G →* D} {P : Level A M}


variable {H : Type u} [Group H] {U Γ : Subgroup H} {ι R : Type u}
    [Fintype ι] [LinearOrder ι] [CommRing R]
    {p b : ℕ} {s : U →* Matrix ι ι R}

def projects (p b : ℕ) (R ι : Type u) [CommRing R] [LinearOrder ι] [Fintype ι] (z : M)
    (D : Type u) [Group D] [MulAction D M] :=
  Finite (stabilizer D z) ∧
    ∃ s : stabilizer D z →* Matrix ι ι R, Function.Injective s ∧
      ∀ g, (reduce p b s g).BlockTriangular id

theorem projects_of_subsingleton [Subsingleton D] (z : M) :
    projects p b R ι z D :=
  ⟨inferInstance,1,fun _ _ _ ↦ Subsingleton.elim _ _,
   fun _ ↦ by simp only [reduce,MonoidHom.comp_apply,MonoidHom.one_apply,map_one]
              exact Matrix.blockTriangular_one⟩

variable {L : Level (H ⧸ Γ) M} {v : U →* D}
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [DiscreteTopology Γ]

theorem Factor.project (e : Factor L v) (hu : IsCompact (U : Set H))
    (h : ∀ a : H ⧸ Γ, Function.Injective (v.comp (stabilizer U a).subtype))
    (t : ∀ a : H ⧸ Γ, Function.Injective (s.comp (stabilizer U a).subtype))
    (w : ∀ g : U, (reduce p b s g).BlockTriangular id)
    (z : M) : projects p b R ι z D := by
  obtain ⟨a,rfl⟩ := L.onto z
  haveI := finite_stabilizer hu a
  let f := (e.equivalence a (h a)).symm
  refine ⟨Finite.of_injective _ f.injective,
    (s.comp (stabilizer U a).subtype).comp f.toMonoidHom, (t a).comp f.injective,?_⟩
  exact fun g ↦ w (f g).val

end BUFM.Control.Adeles

end
end


-- Positive.InverseKernel
section


/-! # Freeness for the inverse right translation convention -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}


open Adeles
variable {P : Level M Y} {X Δ : Type u} [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y]
    {Q : Level M X}

theorem free_on_kernel (hk : Kernel P χ) (hs : Function.Surjective χ)
    (ha : ∀ u : U, ∀ z, P.π (u.val⁻¹ • z) = χ u • P.π z)
    (ht : ∀ z : M, ∀ u : U, u • z = z → χ u = 1) : Free D Y := by
  intro y d e he
  obtain ⟨z,rfl⟩ := P.onto y
  obtain ⟨u,rfl⟩ := hs d
  obtain ⟨v,rfl⟩ := hs e
  have t : P.π (u.val⁻¹ • z) = P.π (v.val⁻¹ • z) :=
    (ha u z).trans (he.trans (ha v z).symm)
  obtain ⟨a,h,hz⟩ := (hk _ _).mp t
  have w := ht z (v*(a*u⁻¹)) (by
    rw [mul_smul,mul_smul]
    change v.val • (a • u.val⁻¹ • z) = _
    rw [hz,smul_inv_smul])
  rw [map_mul,map_mul,h,map_inv,one_mul,mul_inv_eq_one] at w
  exact w.symm

theorem kernel_cover (hq : Q.By U) (hk : Kernel P χ) (hs : Function.Surjective χ)
    (ha : ∀ u : U, ∀ z, P.π (u.val⁻¹ • z) = χ u • P.π z)
    (ht : ∀ z : M, ∀ u : U, u • z = z → χ u = 1)
    (hp : Parallel Q P U Δ) :
    ∃ C : Cover Δ D X Y, Q.Compatible P C.π := by
  have k : Kernel P χ⁻¹ := by
    intro a b
    simpa only [MonoidHom.inv_apply,inv_eq_one] using hk a b
  have r : Realizes P χ⁻¹ := by
    intro u a
    simpa only [Subgroup.coe_inv,inv_inv,map_inv,MonoidHom.inv_apply] using (ha u⁻¹ a).symm
  exact Kernel.cover hq k r (inv_involutive.surjective.comp hs) (free_on_kernel hk hs ha ht) hp

end BUFM.Control

end
end


-- Positive.SliceRecovery
section


/-! # Recovering the factors and translation parameters from the measured data -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


theorem position_eq (hb : f.comp (D.base P) = g.comp (D.base P)) (k : T)
    {W : GL ι A} (hh : GeneralLinearGroup.map f (displaced P k W) =
      GeneralLinearGroup.map g (displaced P k W)) :
    f ∘ position P k = g ∘ position P k := by
  have ha := congrArg Units.val hh
  rw [displacement,displacement,hb] at ha
  funext e
  have he := Matrix.ext_iff.mpr ha e.val.1 e.val.2
  rw [Pattern.Basis.entry _ _ e.property,Pattern.Basis.entry _ _ e.property] at he
  exact add_left_cancel he

theorem blocks_eq (k : D.mov)
    (hb : GeneralLinearGroup.map f (frames P U k.val) =
      GeneralLinearGroup.map g (frames P U k.val))
    (ha : (GeneralLinearGroup.map f).comp (action P U k) =
      (GeneralLinearGroup.map g).comp (action P U k)) :
    push P f k = push P g k := by
  rw [action_map,action_map,hb] at ha
  have ht : transport (GeneralLinearGroup.map g (frames P U k.val))
      (push P f k) = transport (GeneralLinearGroup.map g (frames P U k.val))
      (push P g k) := by
    apply MonoidHom.ext
    intro x
    obtain ⟨u,rfl⟩ := (X.ord k.val).pro.onto.surjective x
    exact DFunLike.congr_fun ha u
  have he := congrArg (transport (GeneralLinearGroup.map g (frames P U k.val))⁻¹) ht
  rw [back,back] at he
  exact he

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceModelDetermination
section


/-! # Detection by the recorded local entries when all ordinary places move -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}

namespace Model
variable (M : Model P U R Y)
include M

theorem determines {O₁ : Type u} [CommRing O₁] [Fintype T] [Fintype (Polar.Cells Q)]
    (hm : ∀ k : X.t, k ∈ D.mov) (l : O₁ →+* D.Ring P) :
    Determines (D.base P) (LocalDatum.coordinates Y l) := by
  intro B _ _ _ _ f g hb he
  have h₁ (i : T) :
      (GeneralLinearGroup.map f).comp (Y i).rep = (GeneralLinearGroup.map g).comp (Y i).rep :=
    MonoidHom.ext fun x ↦ Units.ext (Matrix.ext fun k m ↦
      he _ (LocalDatum.rep_mem Y l i x k m))
  have h₂ (k : X.t) : GeneralLinearGroup.map f (frames P U k) =
      GeneralLinearGroup.map g (frames P U k) := by
    rw [← (M.ordinary k).1]
    exact Units.ext (Matrix.ext fun i j ↦ he _ (LocalDatum.basis_mem Y l k i j))
  apply P.ext hb
  · intro i _
    have h := h₁ i.val
    rw [M.variable_p i] at h
    exact blocks_eq i (h₂ _) h
  rintro ⟨i,j⟩
  rcases X.cover i with hi|hi
  · let k : X.t := ⟨i,hi⟩
    have h := h₂ k
    rw [frame_mov _ _ ⟨k,hm k⟩] at h
    exact congrFun (position_eq hb i h) j
  let k : X.s := ⟨i,hi⟩
  have h := DFunLike.congr_fun (h₁ k) (X.away k).σ
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,(M.old k).2.2.2] at h
  exact congrFun (position_eq hb i h) j

end Model
end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceModelFinite
section



/-! # Finiteness of the chart with independent coordinates on the triangular pattern -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


variable [IsLocalRing A] [Fintype T] [Fintype (Polar.Cells Q)] [IsNoetherianRing (D.Ring P)]
    [IsAdicComplete (maximalIdeal (D.Ring P)) (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    {O₁ : Type u} [CommRing O₁] [IsLocalRing O₁] [IsNoetherianRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁] [Finite (ResidueField O₁)]
    {Z : Type u} [Group Z] {l : O₁ →+* A}

theorem Model.finite (M : Model P U R Y) (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (hm : ∀ k : X.t, k ∈ D.mov) (hl : Function.Surjective l)
    (r : Symmetry Q Z) (ν : Z →* (D.Ring P)ˣ) :
    (LocalDatum.charts Y r ν).FiniteChart ((D.base P).comp l) (RingHom.id _) := by
  haveI := toward_finite (D.base P)
  have hr := residue_comp (f := l) (g := D.base P) (residue_surjective.comp hl) (P.geometry (T × Polar.Cells Q) DP CA).2.1
  apply LocalDatum.finite _ _ _ _ CA
  refine Determines.detects (M.determines hm _)
    (CoversResidues.of_base l hr (LocalDatum.base_mem Y _)) (Detects.of_top ?_)
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := hl x
  exact LocalDatum.base_mem Y ((D.base P).comp l) ⟨z,rfl⟩

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.ResidualLattice
section



/-! # Descent from the integral lattice using full good-place polynomials -/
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

open Matrix Dual Multiplicity
variable {k : Type u} [Field k] {j : R →+* k}


open Filter

open Isobaric
variable {O : Type u} [CommRing O] [IsLocalRing O] {S' : Set (Place K)}
    {s : cmGroup ρ →* Matrix ι ι O}

def Agrees (S' : Set (Place K)) (s : cmGroup ρ →* Matrix ι ι O)
    (f : R →+* ResidueField O) :=
  ∀ z : Frobenius K, z.v ∉ S' → ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    (cmResidual ρ f g).charpoly = ((residue O).mapMatrix (s g)).charpoly

def IntegralForms (s : cmGroup ρ →* Matrix ι ι O) :=
  ∀ k, IsLocallyConstant (fun g ↦ (modPower O k).mapMatrix (s g))

theorem IntegralForms.first (hs : IntegralForms s) :
    IsLocallyConstant (fun g ↦ (residue O).mapMatrix (s g)) := by
  let property := fun I : Ideal O ↦
    IsLocallyConstant (fun g ↦ (Ideal.Quotient.mk I).mapMatrix (s g))
  have he : property (maximalIdeal O ^ 1) := hs 1
  rw [pow_one] at he
  exact he

variable [CharZero K] {f : R →+* ResidueField O}
theorem Agrees.everywhere (B : Primes.Ground L p ρ) (C : Chebotarev K) (h : S'.Finite)
    (hs : IntegralForms s) (hf : Agrees S' s f) (g : cmGroup ρ) :
    (cmResidual ρ f g).charpoly = ((residue O).mapMatrix (s g)).charpoly :=
  B.residual_agree C h f Matrix.charpoly _ (hs.first.comp Matrix.charpoly) hf g

theorem Agrees.unipotent (B : Primes.Ground L p ρ) (C : Chebotarev K) (h : S'.Finite)
    (hs : IntegralForms s) (hf : Agrees S' s f) (g : cmGroup ρ) (hg : cut p ρ g.val = 1) :
    ((residue O).mapMatrix (s g)).charpoly = (1 : Matrix ι ι (ResidueField O)).charpoly := by
  rw [← hf.everywhere B C h hs]
  change (f.mapMatrix (ρ g.val).mat.val).charpoly = _
  rw [show ρ g.val = 1 from congrArg Prod.fst hg,Point.mat_one,Units.val_one,map_one]

omit [CharZero K] in
theorem cut_le_cm : (cut p ρ).ker ≤ cmGroup ρ := by
  intro g hg
  change d.δ (ρ g).tag = 1
  rw [show ρ g = 1 from congrArg Prod.fst (show cut p ρ g = 1 from hg),Point.tag_one,map_one]

def CMUnramified (S : Set (Place K)) (s : cmGroup ρ →* Matrix ι ι O) :=
  ∀ v ∉ S, ∀ w, Above w v → ∀ g : cmGroup ρ, InertiaAt w g.val → s g = 1

theorem Agrees.killed [CharP (ResidueField O) p] [IsHausdorff (maximalIdeal O) O]
    {V : Set (Place K)} (M : Source V p (cut p ρ))
    (B : Primes.Ground L p ρ) (C : Chebotarev K) (h : S'.Finite)
    (hs : IntegralForms s) (hf : Agrees S' s f) (hu : CMUnramified V s)
    (x : cmGroup ρ) (hx : M.π x.val = 1) : s x = 1 :=
  M.through_adic ((B.lc.comp fun z ↦ d.δ z.tag).isOpen_fiber 1) cut_le_cm
    hs hu (hf.unipotent B C h hs) x hx

end BUFM.Primes

end
end
