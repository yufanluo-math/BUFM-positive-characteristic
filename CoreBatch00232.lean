import CoreBatch00223
import BUFM.ResidueOver
import Positive.DescentOrigin
import Positive.DescentTower
import CoreBatch00120
import BUFM.SpecializeFinite
import Positive.CoarseUnique
import Positive.PushRaw
import BUFM.LiftConfiguration
import BUFM.SmallComplement
import BUFM.ResidualSeed
import BUFM.ResidualLimit
import BUFM.PullBasis
import BUFM.MarkedBranch
import BUFM.FiniteSource


-- Positive.ExtractFibre
section



/-! # An actual proper algebra over a finite field controlling a nonspanning prime -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Finite ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] [CharP (ResidueField S) p]
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [Fintype τ] [IsDomain S]
    {ψ : MvPowerSeries τ Λ →+* S} {rel : Finset (RingHom.ker ψ)}
    {deg : T → ℕ} {b₀ dim : ℕ}

include Y hw hd hW he ha hk hv in
theorem extract_fibre (CA : Series.CommutativeAlgebra.{u}) (norm : Curves.Normalize.{u} p)
    (cv : Continuous v) (hm : ∀ i, n₀ i ≤ deg i + 2)
    (hb : ringKrullDim Λ = b₀) (hs : ringKrullDim S = dim)
    (h : ¬ A.Spanning (Ω.q.comp v) (algebraMap S (FractionRing S))) (hψ : Function.Surjective ψ)
    (base : ∀ z, ∃ y, ψ (MvPowerSeries.C τ Λ y) = (ν z).val)
    (det : Detects (ψ.comp (MvPowerSeries.C τ Λ)) A.t A.f (extras A.Y Z₀)) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (ρ : S →+* k)
      (V : Subalgebra k (Mat ι k)), V.toSubmodule < GeneralBUFM.positions k P ∧
      dim + places * archRank ρ (A.t e).mat V ≤
        b₀ + Fintype.card ι * Fintype.card J +
          (∑ i, deg i * (use_flags he Z₀).count ρ V i) +
            10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  have ht (i : (Ω.q.comp v).ker) : (A.t i.val).tag = 1 := by
    have hh := congrArg Point.tag (Y.match_orig i.val)
    rw [Point.map_tag,Y.tags,show Ω.q (v i.val) = 1 from i.property,map_one] at hh
    exact hh
  obtain ⟨I⟩ := Lattice.has_tests
    (A := SubDual.imageAlgebra (Ω.q.comp v) ht (FractionRing S)) (representation A.t (Ω.q.comp v) ht) rfl
  obtain ⟨W,s,_,hv',_⟩ := Curves.through_prime (CA.pit S) norm (Ideal.bot_prime)
    (show I.a ∉ (⊥ : Ideal S) from I.nz)
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective W.D (FractionRing W.D))).mpr hv'
  haveI := (CA.complete Λ τ).1
  obtain ⟨rel,hr⟩ := Jet.exists_full (RingHom.ker ψ)
  choose y hy using hψ
  let Q : Chart ψ rel := ⟨y,hy,hr⟩
  exact ⟨ResidueField W.D,inferInstance,inferInstance,(residue W.D).comp s,_,
    proper_curve h I hn,
    tower_dimension D Y hw hd hv hW he ha hk Z₀ Q I CA cv hm hb hs hn base det⟩

end BUFM.SectionNine

end
end


-- Positive.ResidueDescent
section




/-! # Comparison of the two residual descriptions of the marked point -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Series
universe u v w
set_option maxHeartbeats 1200000

variable {R S k : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Field k] [Finite k]

theorem residue_factor (u : S →+* k) :
    ∃ r : ResidueField S →+* k, ∀ a, r (residue S a) = u a := by
  haveI := to_finite u
  have h : maximalIdeal S ≤ RingHom.ker u := by
    intro a ha
    exact not_not.mp fun h ↦ ha (isUnit_of_map_unit u a (isUnit_iff_ne_zero.mpr h))
  exact ⟨Ideal.Quotient.lift (maximalIdeal S) u h,fun _ ↦ rfl⟩

theorem extend_residue {f : S →+* R} [IsLocalHom f]
    (hs : Function.Surjective ((residue R).comp f)) (u : S →+* k) :
    ∃ r : R →+* k, r.comp f = u := by
  obtain ⟨v,hv,_⟩ := residue_under f hs
  obtain ⟨w,hw⟩ := residue_factor u
  exact ⟨w.comp v,RingHom.ext (fun a ↦ (congrArg w (hv a)).trans (hw a))⟩

end BUFM.SectionNine

end
end


-- Positive.DescentRanks
section


/-! # The real rank and all the individual flag ranks in the two residual descriptions -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar Series Marked Polynomial
open BUFM.Dual (Mat)
open BUFM.Flags (Over)
universe u v w
set_option maxHeartbeats 1200000

variable {ι U Z ξ R S : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U] [TopologicalSpace U]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {μ : Z →* Sˣ}
    {f : S →+* R} [IsLocalHom f] (hf : Function.Injective f)
    (hm : ∀ z, f (μ z).val = (ν z).val)
    
    {t : U →* Point d ν} {w : ξ → U}

variable {T J : Type u} {L : T → Type u} {X : LocalValues L d ν} {X' : LocalValues L d μ}
    {Y : T → Point d ν} {g : J → R[X]} {m : Words U L J}
    {G : T → BUFM.Flags.Chart ι (ResidueField R)} {n : T → ℕ}
    {A : LocalCharts X G n}

variable {z : Position ξ ι T J → R} {A₀ : Raw w d ν z}
    {z' : Position ξ ι T J → S} {B₀ : Raw w d μ z'}

variable {G' : T → BUFM.Flags.Chart ι (ResidueField S)} {A' : LocalCharts X' G' n}


namespace TableDescent
variable (D : TableDescent hm A₀ A B₀ A')
include D

variable {k : Type u} [Field k] (ρ : R →+* k) (V : Subalgebra k (Mat ι k))

omit [IsLocalHom f] in
theorem arch (e : U) :
    archRank (ρ.comp f) (B₀.t e).mat V = archRank ρ (A₀.t e).mat V := by
  have he : GeneralLinearGroup.map f (B₀.t e).mat = (A₀.t e).mat :=
    congrArg Point.mat (D.rep e)
  rw [← he]
  rfl

omit [IsLocalHom f] in
theorem flag_rank (he : AdicEquations m A₀.t X A₀.Y A₀.f)
    (he' : AdicEquations m B₀.t X' B₀.Y B₀.f) (i : T) :
    (use_flags he' A').count (ρ.comp f) V i = (use_flags he A).count ρ V i := by
  have hy : GeneralLinearGroup.map f (B₀.Y i).mat = (A₀.Y i).mat :=
    congrArg Point.mat (D.frame i)
  have hu : GeneralLinearGroup.map f (frame B₀.Y A' i) = frame A₀.Y A i := by
    rw [frame,frame,map_mul,hy,D.flag]
  change finrank k ↥(V.toSubmodule ⊓ SectionNine.flag (ρ.comp f) (frame B₀.Y A' i)
        (fun a b ↦ (G' i).idx a ≤ (G' i).idx b)) =
    finrank k ↥(V.toSubmodule ⊓ SectionNine.flag ρ (frame A₀.Y A i)
        (fun a b ↦ (G i).idx a ≤ (G i).idx b))
  rw [← hu,D.idx]
  rfl

end TableDescent
end BUFM.SectionNine

end
end


-- Positive.FiniteFibre
section






/-! # A single residual algebra controls the dimension of the original prime -/
noncomputable section
namespace BUFM.SectionNine
open Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Fintype ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] 
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
    [IsDomain S]
    {deg : T → ℕ} {b₀ dim : ℕ}

open Series
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {o : O →+* S} {ω : Z →* Oˣ} {φ : MvPowerSeries (Position ξ ι T J) Λ →+* S}
    {c₀ : Position ξ ι T J → Λ} [Fintype (Cells P)]

include Y hw hd hW he ha hk hv in
theorem finite_fibre (CA : CommutativeAlgebra.{u}) (norm : Curves.Normalize.{u} p)
    (cv : Continuous v) (hm : ∀ i, n₀ i ≤ deg i + 2)
    (hb : ringKrullDim O = b₀) (hs : ringKrullDim S = dim)
    (ho : Function.Surjective ((residue S).comp o)) (hω : ∀ z, o (ω z).val = (ν z).val)
    (hp : Function.Surjective φ)
    (hC : Z₀.FiniteChart o (φ.comp (MvPowerSeries.C (Position ξ ι T J) Λ)))
    (hc : ∀ i, φ (translated c₀ i) = record w A.t A.Y A.f i)
    (bad : ∀ b : Cells P → U, (∀ i, Ω.q (v (b i)) = 1) → A.basisElement b = 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (ρ : S →+* k)
      (V : Subalgebra k (Mat ι k)), V.toSubmodule < GeneralBUFM.positions k P ∧
      dim + places * archRank ρ (A.t e).mat V ≤
        b₀ + Fintype.card ι * Fintype.card J +
          (∑ i, deg i * (use_flags he Z₀).count ρ V i) +
            10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 := by
  obtain ⟨W,π,hπ,c,hp',hx⟩ := generated_ring CA ho (table w A.t A.f (extras A.Y Z₀))
  haveI := toward_finite W.f
  haveI := toward_finite W.c
  haveI := Primes.charp_over (p := p) W.c
  let μ := induced W.c ω
  have hf (z) : W.f (μ z).val = (ν z).val := (W.base _).trans (hω z)
  obtain ⟨z',B,X',G',C',H,he'⟩ := descend_table W.inj hf Z₀ hw he (fun i ↦ ⟨_,hx i⟩)
  obtain ⟨Y'⟩ := H.toDescends.origin hf Y hv
  have hs' : ringKrullDim W.A = dim :=
    (H.finite_dim W.inj hf (b := o) (fun _ ⟨y,hy⟩ ↦ ⟨_,(W.base y).trans hy⟩) hp hC hc).symm.trans hs
  have hh := H.nonspanning W.inj hf (K := FractionRing W.A) Y' bad
  have det := from_table (r := B.t) (g := B.f) (Z₀ := extras B.Y C') (c := c) hp' w id
    (fun i ↦ W.inj ((hx i).trans (H.table_map hf i).symm))
  have base (z) : ∃ y, π (MvPowerSeries.C _ O y) = (μ z).val :=
    ⟨(ω z).val, (DFunLike.congr_fun hπ (ω z).val).symm⟩
  let D' := Tower.descend W.inj hf H.old D
  obtain ⟨k,_,_,ρ,V,hV,hr⟩ := extract_fibre D' Y' hw hd hv hW he'
    (H.toDescends.anchor W.inj hf ha) (H.toDescends.kernel W.inj hf hk) C'
    CA norm cv hm hb hs' hh hp' base det
  obtain ⟨r,rfl⟩ := extend_residue (W.surj_res ho) ρ
  refine ⟨k,inferInstance,inferInstance,r,V,hV,?_⟩
  simp only [H.arch hf r V e,H.flag_rank hf r V he he'] at hr
  exact hr

end BUFM.SectionNine

end
end


-- Positive.UniversalGap
section



/-! # A flag inequality over every finite residue extension -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

def stabilizer (G : BUFM.Flags.Chart ι k) (f : k →+* E) :=
  twisted (f.mapMatrix G.U.val) (f.mapMatrix G.U.inv)
    (positions E (fun a b ↦ G.idx a ≤ G.idx b))

def flagCount (G : BUFM.Flags.Chart ι k) (f : k →+* E)
    (V : Subalgebra E (Mat E ι)) :=
  finrank E ↥(V.toSubmodule ⊓ stabilizer G f)

def skewRank (σ : Equiv.Perm ι) (V : Subalgebra E (Mat E ι)) :=
  finrank E ↥(V.toSubmodule.map (skew E σ))

variable [Fintype T]

def UniversalGap (P : ι → ι → Prop) (σ : Equiv.Perm ι) (G : T → BUFM.Flags.Chart ι k)
    (d : T → ℕ) (deg main gap : ℕ) : Prop :=
  ∀ (E : Type u) [Field E] [Finite E] (f : k →+* E)
    (V : Subalgebra E (Mat E ι)), V.toSubmodule < positions E P →
    2 * (∑ i, d i * flagCount (G i) f V) + gap ≤ 2 * (deg * skewRank σ V) + main

theorem UniversalGap.push (h : UniversalGap P σ G d deg main gap) (j : k →+* E) :
    UniversalGap P σ (fun i ↦ (G i).over j) d deg main gap := by
  intro L _ _ f V hV
  exact h L (f.comp j) V hV

def Large (ι T : Type u) [Fintype ι] [Fintype T] (gap : ℕ) : Prop :=
  2 * (10 * (Fintype.card T + 1) * Fintype.card ι ^ 4 + Fintype.card ι ^ 2 + 3) ≤ gap

end BUFM.SectionTen

end
end


-- Positive.ResidualRanks
section


/-! # Reading the real and finite-place contributions in the residual basis -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

variable {S : Type u} [CommRing S] [IsLocalRing S] (f : ResidueField S →+* E)
    (V : Subalgebra E (Mat E ι))

theorem perm_map (r : k →+* E) (σ : Equiv.Perm ι) :
    r.mapMatrix (Pattern.perm σ) = Pattern.perm σ := by
  ext i j
  simp [Pattern.perm]

theorem residual_arch (x : GL ι S) (hs : Function.Involutive σ)
    (hx : (residue S).mapMatrix x.val = Pattern.perm σ) :
    archRank (f.comp (residue S)) x V = skewRank σ V := by
  have hy : (residue S).mapMatrix x.inv = Pattern.perm σ := by
    have he : σ.symm = σ := Equiv.ext fun i ↦ (σ.symm_apply_eq.mpr (hs i).symm)
    have hp := Pattern.perm_reverse (R := ResidueField S) σ
    rw [he] at hp
    rw [← one_mul ((residue S).mapMatrix x.inv),← hp,Matrix.mul_assoc,← hx,← map_mul,
      x.val_inv,map_one,mul_one]
  have h₁ : (f.comp (residue S)).mapMatrix x.val = Pattern.perm σ :=
    (congrArg f.mapMatrix hx).trans (perm_map f _)
  have h₂ : (f.comp (residue S)).mapMatrix x.inv = Pattern.perm σ :=
    (congrArg f.mapMatrix hy).trans (perm_map f _)
  rw [archRank,h₁,h₂,Lattice.permutation_norm σ hs]
  rfl

variable {U Z : Type u} [Group U] [TopologicalSpace U] [Group Z] [IsNoetherianRing S]
    {D : Symmetry P Z} {ν : Z →* Sˣ} {J : Type u} {L : T → Type u} {m : Words U L J}
    {r : U →* Point D ν} {X : LocalValues L D ν} {Y : T → Point D ν} {g : J → Polynomial S}
    {G₀ : T → BUFM.Flags.Chart ι (ResidueField S)} {n : T → ℕ}
    (H : AdicEquations m r X Y g) (A : LocalCharts X G₀ n)

theorem residual_flag (hy : StrictFrames Y) (i : T) :
    (use_flags H A).count (f.comp (residue S)) V i = flagCount (G₀ i) f V := by
  have he : GeneralLinearGroup.map (residue S) (frame Y A i) = (G₀ i).U := by
    apply Units.ext
    change (residue S).mapMatrix ((Y i).mat.val * (A.flag i).val) = _
    rw [map_mul,hy,one_mul,A.residue_flag]
  unfold flagCount stabilizer
  rw [← he]
  rfl

end BUFM.SectionTen

end
end


-- Positive.AlgebraBound
section


/-! # Using the uniform flag gap in the dimension estimate -/
noncomputable section
namespace BUFM.SectionTen
open SectionNine Matrix Module IsLocalRing Polar CompactSupport Jet Characters Induction Marked
open BUFM.Dual (Mat)
universe u v w
set_option maxHeartbeats 1200000

variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Sˣ}
    {L : T → Type u} {m : Words U L J} {a : T}
    {z : Position ξ ι T J → S} {A : Raw w d ν z} {X : LocalValues L d ν}
    [Fintype T] [Fintype J] {p k h c loss : ℕ} [Fact p.Prime]
    {C : Type u} [Field C] {b : Cells P → U}
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ} {n : ℕ}

variable {Ω : FixedBase d p} {v : U →* Ω.Γ} {u : ℕ → U →* Ω.Γ}
    {e : U} {H₀ : Subgroup Ω.Γ} {root : ∀ i, ℕ → L i}
    {tag : ∀ i : (Ω.q.comp v).ker, (A.t i.val).tag = 1}
variable [IsTopologicalGroup U] [Fintype ξ] [Finite Z] [Finite (ResidueField S)]
    (D : Tower Ω K m X e H₀ v u root C loss)
    (Y : Origin A Ω v H₀) (hw : Generates w) (hd : Diagonal K σ)

variable [IsAlgClosed C] [CharZero C] {places : ℕ}
    (hv : Function.Surjective v) (hW : ∀ i, Fintype.card (D.levels i).W = places)
    (he : AdicEquations m A.t X A.Y A.f) (ha : A.Y a = 1) (hk : limit K ≤ A.t.ker)

variable [CompactSpace U] {F₀ : T → BUFM.Flags.Chart ι (ResidueField S)}
    {n₀ : T → ℕ} (Z₀ : LocalCharts X F₀ n₀)
    [IsAdicComplete (maximalIdeal S) S] 
    {Λ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
    [IsDomain S]
    {deg : T → ℕ} {b₀ dim : ℕ}

open Series
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {o : O →+* S} {ω : Z →* Oˣ} {φ : MvPowerSeries (Position ξ ι T J) Λ →+* S}
    {c₀ : Position ξ ι T J → Λ} [Fintype (Cells P)]

variable {π : Equiv.Perm ι} {main gap dim₀ : ℕ}

include Y hw hd hW he ha hk hv in
theorem algebra_bound (CA : CommutativeAlgebra.{u}) (norm : Curves.Normalize.{u} p)
    (cv : Continuous v) (hm : ∀ i, n₀ i ≤ deg i + 2)
    (hb : ringKrullDim O = b₀) (hs : ringKrullDim S = dim)
    (ho : Function.Surjective ((residue S).comp o)) (hω : ∀ z, o (ω z).val = (ν z).val)
    (hp : Function.Surjective φ)
    (hC : Z₀.FiniteChart o (φ.comp (MvPowerSeries.C (Position ξ ι T J) Λ)))
    (hc : ∀ i, φ (translated c₀ i) = record w A.t A.Y A.f i)
    (bad : ∀ b : Cells P → U, (∀ i, Ω.q (v (b i)) = 1) → A.basisElement b = 0)
    (hsq : Function.Involutive π)
    (hpair : (residue S).mapMatrix (A.t e).mat.val = Pattern.perm π)
    (hy : StrictFrames A.Y) (gap_est : UniversalGap P π F₀ deg places main gap)
    (hl : Large ι T gap)
    (ht : 2 * (b₀ + Fintype.card ι * Fintype.card J) + main ≤ 2 * dim₀) :
    dim + Fintype.card ι ^ 2 + 3 ≤ dim₀ := by
  obtain ⟨k,_,_,ρ,V,hV,h⟩ := finite_fibre D Y hw hd hv hW he ha hk Z₀
    CA norm cv hm hb hs ho hω hp hC hc bad
  obtain ⟨f,hf⟩ := residue_factor ρ
  have hρ : f.comp (residue S) = ρ := RingHom.ext hf
  rw [← hρ,residual_arch f V _ hsq hpair] at h
  simp only [residual_flag f V he Z₀ hy] at h
  have hg := gap_est k f V hV
  unfold Large at hl
  omega

end BUFM.SectionTen

end
end


-- Positive.ProperComplement
section




/-! # Uniform codimension on the entire complement for arbitrary residual representations -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves SectionTen SectionNine
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    {A : Presentation w d ν K m a}
    (M : Tower F K m A.old e H₀ v u root E loss)
    (orig : Origin A.raw F v H₀) (hv : Function.Surjective v) (hcv : Continuous v)
    (hu : M.UniformReal z deg)
    (hd : Diagonal K σ)
    (hn : ∀ i, n i ≤ D₀ i + 2) (hδ : ringKrullDim O = δ)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    {τ : Equiv.Perm ι} {main gap dim : ℕ}
    [Fintype (Cells P)]

namespace Presentation

include M orig hv hcv hu hd hn hδ CA norm in
set_option maxHeartbeats 1300000 in
theorem proper_complement {b : O →+* (MvPowerSeries (Position ξ ι T J) Λ)}
    {G : T → Chart ι (ResidueField (MvPowerSeries (Position ξ ι T J) Λ))} {C : LocalCharts A.old G n}
    (hres : Function.Surjective ((residue (MvPowerSeries (Position ξ ι T J) Λ)).comp b))
    (hν : ∀ i, b (ω i).val = (induced (MvPowerSeries.C (Position ξ ι T J) Λ) ν i).val)
    (hy : StrictFrames A.raw.Y)
    (hC : C.FiniteChart b (MvPowerSeries.C (Position ξ ι T J) Λ))
    (hsq : Function.Involutive τ)
    (hpair : (residue (MvPowerSeries (Position ξ ι T J) Λ)).mapMatrix (A.raw.t e).mat.val =
      Pattern.perm τ)
    (gap_est : UniversalGap P τ G D₀ deg main gap)
    (hl : Large ι T gap)
    (hm : 2 * (δ + Fintype.card ι * Fintype.card J) + main ≤ 2 * dim) :
    A.CoarseComplement (F.q.comp v) dim := by
  intro W hW hi bad c hr
  haveI := (CA.complete Λ (Position ξ ι T J)).2
  haveI := residue_series (Λ := Λ) (τ := (Position ξ ι T J))
  let R := (MvPowerSeries (Position ξ ι T J) Λ) ⧸ W
  let φ := Ideal.Quotient.mk W
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' φ hs
  haveI := IsLocalHom.of_surjective φ hs
  haveI := quot_complete φ hs
  have he := surj_residue φ hs
  haveI := Finite.of_surjective _ he
  let κ := induced φ (induced (MvPowerSeries.C (Position ξ ι T J) Λ) ν)
  have hφ (i) : φ (induced (MvPowerSeries.C (Position ξ ι T J) Λ) ν i).val = (κ i).val := rfl
  have hker : RingHom.ker φ = W := Ideal.mk_ker
  have V := A.raw.adic_special φ hφ (limit K) m a A.old A.tags (by rw [hker]; exact hi)
  have hb : Function.Surjective ((residue R).comp (φ.comp b)) := by
    intro x
    obtain ⟨y,rfl⟩ := he x
    obtain ⟨z,rfl⟩ := hres y
    exact ⟨z,(ResidueField.map_residue φ _).symm⟩
  obtain ⟨Y⟩ := push_origin orig hφ
  have hbad (b : Cells P → U) (hb : ∀ i, F.q (v (b i)) = 1) :
      (push_raw A.raw hφ).basisElement b = 0 := by
    have hzero : A.raw.basisElement b ∈ W := Classical.byContradiction fun h ↦ bad ⟨b,hb,h⟩
    exact (matrix_det (B₀ := A.raw) hφ b).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hzero)
  have hpair' : (residue R).mapMatrix ((push_raw A.raw hφ).t e).mat.val = Pattern.perm τ := by
    change (residue R).mapMatrix (φ.mapMatrix (A.raw.t e).mat.val) = _
    rw [reduce_entries,hpair,perm_map]
  exact algebra_bound (M.push hφ) Y A.dense hd hv (fun i ↦ (hu i).1) V.equations V.anchor
    V.kernel (C.push hφ) CA norm hcv hn hδ hr hb (ω := ω) (fun i ↦ congrArg φ (hν i))
    hs (hC.push hφ) V.coordinates hbad hsq hpair' (hy.push hφ) (gap_est.push _) hl hm

end Presentation
end BUFM.Polar

end
end


-- Positive.WideSeed
section





/-! # Local irreducibility for a pointed problem from its residual flag estimate -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "SeedVars" => Position ξ ι T J
local notation "SeedRing" => MvPowerSeries SeedVars Λ
local notation "seedMap" => MvPowerSeries.C SeedVars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves SectionTen
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p] [CharP (ResidueField O) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    {A : Presentation w d ν K m a}
    (M : Tower F K m A.old e H₀ v u root E loss)
    (orig : Origin A.raw F v H₀) (hv : Function.Surjective v) (hcv : Continuous v)
    (hu : M.UniformReal z deg)
    (hd : Diagonal K σ)
    (hn : ∀ i, n i ≤ D₀ i + 2) (hδ : ringKrullDim O = δ)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    {main gap dim : ℕ}
    [Fintype (Cells P)]

namespace Presentation
open Geometry
variable {b : O →+* Λ}
    {ρ : U →* Point d (induced (residue Λ) ν)} {X₀ : LocalValues L d ν}
    {G : T → Chart ι (ResidueField Λ)} {C : LocalCharts X₀ G n}
    (hA : A.AtResidual X₀ ρ)
    (hseed : ∀ s, residue Λ (A.c s) = seed w ρ s)
    (hres : Function.Surjective ((residue Λ).comp b))
    (hν : ∀ i, b (ω i).val = (ν i).val)
    (hC : C.FiniteChart b (RingHom.id Λ))
    (hp : (ρ e).mat.val = perm (d.π (ρ e).tag)) (hs : Function.Involutive (d.π z))
    (hvtag : (ρ e).tag = z)
    (gap_est : UniversalGap P (d.π z) G D₀ deg main gap)
    (hl : Large ι T gap)
    (hm : 2 * (δ + Fintype.card ι * Fintype.card J) + main ≤ 2 * dim)
include M orig hv hcv hu hd hn hδ CA norm hA hseed hres hν hC hp hs hvtag gap_est hl hm


omit [CharP (ResidueField Λ) p] in
set_option maxHeartbeats 800000 in
theorem wide_complement :
    A.CoarseComplement (F.q.comp v) dim := by
  haveI := base_local (σ := SeedVars) (R := Λ)
  have h : Function.Surjective (ResidueField.map seedMap) := residue_onto
  have hb : Function.Surjective ((residue SeedRing).comp ((seedMap).comp b)) := by
    intro x
    obtain ⟨y,rfl⟩ := h x
    obtain ⟨u,rfl⟩ := hres y
    exact ⟨u,(ResidueField.map_residue seedMap _).symm⟩
  have hc (z) : seedMap (ν z).val = (induced seedMap ν z).val := rfl
  have hf : ∃ C' : LocalCharts A.old (fun i ↦ (G i).over (ResidueField.map seedMap)) n,
      C'.FiniteChart ((seedMap).comp b) seedMap := by
    rw [hA.1]
    exact ⟨C.push hc,hC.push hc⟩
  obtain ⟨C',hc'⟩ := hf
  have hpair := hA.pairing hp
  rw [(hA.2 e).1,hvtag] at hpair
  exact proper_complement M orig hv hcv hu hd hn hδ CA norm hb (ω := ω)
    (fun i ↦ congrArg seedMap (hν i)) (strict_frames hseed) hc' hs hpair
    (gap_est.push (ResidueField.map seedMap)) hl hm

set_option maxHeartbeats 800000 in
theorem wide_unique (conn : Connectedness.{u}) (hloc : NormalLocal Λ)
    {r : ℕ} (hr : ringKrullDim Λ = r) (cfg : Configuration F A.raw A.old root e)
    (hb : dim + loss = r + Fintype.card ι * Fintype.card J) :
    ∃ Q ∈ A.ideal.minimalPrimes,
      A.SpansAt (F.q.comp v) Q ∧ ringKrullDim (SeedRing ⧸ Q) = dim ∧
      Ideal.comap seedMap Q = ⊥ ∧ ∀ P ∈ A.ideal.minimalPrimes, P = Q := by
  have bad := wide_complement M orig hv hcv hu hd hn hδ CA norm
    hA hseed hres hν hC hp hs hvtag gap_est hl hm
  exact coarse_unique M orig hd CA conn norm hloc hr cfg hb bad

end Presentation
end BUFM.Polar

end
end


-- Positive.WideComponent
section




/-! # One component of the framed ring over a normal local base -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "ComponentVars" => Position ξ ι T J
local notation "ComponentRing" => MvPowerSeries ComponentVars Λ
local notation "componentMap" => MvPowerSeries.C ComponentVars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves SectionTen
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p] [CharP (ResidueField O) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    [TotallyDisconnectedSpace F.Γ]
    {main gap dim : ℕ}
    [Fintype (Cells P)] {X₀ : LocalValues L d ν}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)}
    (M : Tower F K m X₀ e H₀ v u root E loss)
    (hw : FreeOn w) (hu : M.UniformReal z deg)
   
    (hn : ∀ i, n i ≤ D₀ i + 2) (hδ : ringKrullDim O = δ)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hp : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (hs : Function.Involutive (d.π z))
    (B : BlockPlan F X₀ root z)

namespace Tower
open Geometry
variable {b : O →+* Λ} 
    {G : T → Chart ι (ResidueField Λ)} {C : LocalCharts X₀ G n}
    (hres : Function.Surjective ((residue Λ).comp b))
    (hν : ∀ i, b (ω i).val = (ν i).val)
    (hC : C.FiniteChart b (RingHom.id Λ))
    (gap_est : UniversalGap P (d.π z) G D₀ deg main gap)
    (hl : Large ι T gap)
    (hm : 2 * (δ + Fintype.card ι * Fintype.card J) + main ≤ 2 * dim)
include M hw hu hn hδ CA norm D hp hs B hres hν hC gap_est hl hm

set_option maxHeartbeats 1000000 in
theorem wide_component (conn : Connectedness.{u}) (hloc : NormalLocal Λ)
    {r : ℕ} (hr : ringKrullDim Λ = r)
    (hb : dim + loss = r + Fintype.card ι * Fintype.card J) (a : T) :
    ∃ A : Presentation w d ν K m a, A.AtResidual X₀ (ρ.comp v) ∧
      (∀ s, residue Λ (A.c s) = seed w (ρ.comp v) s) ∧
      ∃ Q ∈ A.ideal.minimalPrimes,
        A.SpansAt (F.q.comp v) Q ∧ ringKrullDim (ComponentRing ⧸ Q) = dim ∧
        Ideal.comap componentMap Q = ⊥ ∧ ∀ P ∈ A.ideal.minimalPrimes, P = Q := by
  obtain ⟨A,hA,hseed⟩ := M.point CA hw D a
  refine ⟨A,hA,hseed,?_⟩
  obtain ⟨Y⟩ := hA.origin D.lc D.tags D.kernel D.cyclo
  obtain ⟨N,hN⟩ := hA.tower M hu
  obtain ⟨σ,hd⟩ := Marked.select K hw.dense
  have hv := M.move.onto_limit hw.dense
  have hcv := M.move.continuous_limit hw.dense
  have he : (ρ.comp v e).tag = z := (D.tags _).trans (M.arch_tag hu)
  have hb' : BlockPlan F X₀ root (ρ.comp v e).tag := he.symm ▸ B
  exact Presentation.wide_unique N Y hv hcv hN hd hn hδ CA norm hA hseed
    hres hν hC hp hs he gap_est hl hm conn hloc hr (hA.configuration hp hb') hb

end Tower
end BUFM.Polar

end
end


-- Positive.WideBranch
section


/-! # The dominant branch over a marked coefficient ring -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}
variable {Q : ι → ι → Prop} {e : Symmetry Q Z} {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] {μ : Z →* Λˣ}
    {Y : OldPoints L.oldGroup e μ}
open Matrix

open Flags Series Curves Conormal Geometry
namespace Marking.Compatible
variable {N : Marking L p ρ C hS A} (U : Primes.Ground L p ρ) (D : N.Compatible Y)

variable [Fintype (Cells Q)]

variable [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p] [Finite Z]
    {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {b : O →+* Λ} {ω : Z →* Oˣ} {degrees n₀ : T → ℕ}
    {G : T → Chart ι (ResidueField Λ)} {X : LocalCharts Y.values G n₀}
    {δ main gap dim r : ℕ}

include U in
set_option maxHeartbeats 1500000 in
theorem branch (hn : ∀ i, n₀ i ≤ degrees i + 2)
    (hδ : ringKrullDim O = δ) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (plan : BlockPlan D.base Y.values N.G.dual.root N.involution)
    (hres : Function.Surjective ((residue Λ).comp b))
    (hν : ∀ i, b (ω i).val = (μ i).val)
    (hX : X.FiniteChart b (RingHom.id Λ))
    (gap_est : SectionTen.UniversalGap Q (e.π N.involution) G degrees (Fintype.card L.real.W) main gap)
    (hl : SectionTen.Large ι T gap)
    (hm : 2 * (δ + Fintype.card ι * Fintype.card N.J) + main ≤ 2 * dim)
    (conn : Connectedness.{u}) (hloc : NormalLocal Λ) (hr : ringKrullDim Λ = r)
    (hb : dim + N.loss Q = r + Fintype.card ι * Fintype.card N.J) (a : T) :
    Nonempty (D.Branch a dim) := by
  haveI : TotallyDisconnectedSpace D.base.Γ := inferInstanceAs (TotallyDisconnectedSpace N.M.G)
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := (CA.complete Λ N.coords).1
  haveI := toward_finite b
  haveI : CharP (ResidueField O) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    apply (ResidueField.map b).injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero _ p]
  have hs : Function.Involutive (e.π N.involution) := by
    have he : N.involution * N.involution = 1 := by
      rw [show N.involution = _ from N.real]
      change tag ρ (arch L) * tag ρ (arch L) = 1
      rw [← map_mul,(L.real.lift L.real.arch).square,map_one]
    intro k
    rw [← Equiv.Perm.mul_apply,← map_mul,he,map_one,Equiv.Perm.one_apply]
  obtain ⟨pres,ho,hs,q,hq,sp,hq',hp,hu⟩ :=
    D.tower.wide_component N.words.B.free D.uniform hn hδ CA norm
      (D.residual U) (D.pairing U) hs plan hres hν hX gap_est hl hm conn hloc hr hb a
  exact ⟨pres,ho,hs,q,hq,sp,hq',hp,hu⟩

end Marking.Compatible
end BUFM.Primes

end
end


-- BUFM.FullBranch
section



/-! # The full dominant branch over an actual mixed local chart -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [IsNoetherianRing (ChartRing U)] {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]

namespace Marking
abbrev fullDim (N : Marking L p ρ C hS A) (δ : ℕ) :=
  δ + Fintype.card T * Fintype.card ι ^ 2 + Fintype.card ι * Fintype.card N.J +
    Fintype.card L.real.W * Fintype.card ι

namespace Compatible
variable (D : N.Compatible (LocalDatum.old Y e μ))

set_option maxHeartbeats 1800000 in
theorem full_branch (W₀ : ChartSource U Λ δ) (hY : Realization U B c Y)
    (V₀ : Primes.Ground L p ρ)
    (hH : N.G.dual.OnUnits) (hb : CyclotomicWitness ρ p b) (hQ : ∀ i j, Q i j)
    (hs : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1)
    (hw : p = 2 → ∃ o, d.π (ρ (arch L)).tag o = o) (hu : p = 2 → ∀ z, μ z = 1)
    (he : ∀ z, W₀.base (ω z).val = (μ z).val)
    (hd : (∑ i, X.deg i) = Fintype.card L.real.W)
    (est : SectionTen.UniversalGap Q (e.π N.involution) (fun i ↦ (Y i).chart) X.deg
      (Fintype.card L.real.W) (2*(Fintype.card L.real.W * Fintype.card ι)) gap)
    (hl : SectionTen.Large ι T gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (i : T) :
    Nonempty (D.Branch i (N.fullDim δ)) := by
  obtain ⟨hc,_,_,hloc,_⟩ := U.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  obtain ⟨plan⟩ := full_chart_plan D hH hb hY.tests hQ hs hw hu
  refine D.branch V₀ hY.count W₀.dim CA norm plan (W₀.onto_chart DP CA) he
    (W₀.finite hY DP CA e μ) est hl ?_ conn hloc (X.dimension U W₀.size DP CA) ?_ i
  · unfold fullDim
    omega
  simpa only [fullDim,loss,size_eq hQ] using
    X.balance hQ (d.π N.involution) hd δ (Fintype.card N.J)

end Compatible
end Marking
end BUFM.Primes

end
end
