import Extended755.E011
import Packed743.B0062
import Packed743.B0043
import Packed743.B0055
import Packed743.B0045
import CoreBatch00563
import Packed743.B0014


-- Extended755.E012
section




/-! # The exponent and unitarity of a descent from the archimedean trace -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}

theorem exponent_of_induced {C : Cusps D n} {H : Cusps F m} {π : C.Rep} {σ : H.Rep}
    (h : directSumAtInfinity C π H σ) : Modulus.exponent H σ = Modulus.exponent C π := by
  choose t ht using (extension_of_embedding (D:=D) (F:=F))
  have he (s : F →ₐ[ℚ] ℂ) : (t s).comp (IsScalarTower.toAlgHom ℚ F D) = s := by
    ext a
    exact ht s a
  have sum (s : F →ₐ[ℚ] ℂ) :
      (∑ i, H.infinitesimal σ s i) =
      ∑ g : D ≃ₐ[F] D, ∑ i, C.infinitesimal π ((t s).comp (g.restrictScalars ℚ).toAlgHom) i := by
    obtain ⟨e,hg⟩ := enumerate_labels (h (t s))
    rw [he] at hg
    let f := fun i : (D ≃ₐ[F] D) × Fin n ↦
      C.infinitesimal π ((t s).comp (i.1.restrictScalars ℚ).toAlgHom) i.2
    have hv := e.sum_comp f
    rw [Fintype.sum_prod_type] at hv
    exact (Finset.sum_congr rfl fun i _ ↦ (hg i).symm).trans hv
  unfold Modulus.exponent
  apply congrArg Complex.re
  refine (Finset.sum_congr rfl fun s _ ↦ sum s).trans ?_
  exact embedding_sum (fun s ↦ ∑ i, C.infinitesimal π s i) t ht

end CuspOrbit
end Published
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}

theorem Lifts.unitary_of_source (hy : Y.equivariant) (h : SatakeChoice.Independence Y.system)
    (U : Modulus.Laws Y.packets.spectrum Y.symbols.family.weilSystem)
    {π : (Y.packets.classes D n).Rep} {σ : (Y.packets.classes F m).Rep}
    (hb : Lifts (F:=F) (D:=D) (n:=n) (m:=m) Y.packets π σ)
    (hu : unitary Y.packets.spectrum π) : unitary Y.packets.spectrum σ := by
  have he := exponent_of_induced ((hb.formulas hy h).1.labels.weights)
  apply (by_center U σ).mp
  exact he.trans ((by_center U π).mpr hu)

end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E013
section






/-! # A singleton cannot have the good factors of a full orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}

theorem Lifts.no_cuspidal_lift (h : SatakeChoice.Independence Y.system)
    (hd : 1 < finrank F D) {π : (Y.packets.classes D n).Rep}
    {σ : (Y.packets.classes F m).Rep}
    (hb : Lifts (F:=F) (D:=D) (n:=n) (m:=m) Y.packets π σ)
    (τ : (Y.packets.classes D m).Rep) : ¬ ChangeAt Y.packets σ τ := by
  intro hτ
  haveI : NeZero n := ⟨((Y.packets.classes D n).finitePart π).positive.ne'⟩
  haveI : NeZero m := ⟨((Y.packets.classes F m).finitePart σ).positive.ne'⟩
  let a : Y.packets.spectrum.catalogue.Term D := ⟨m,τ⟩
  let b : (D ≃ₐ[F] D) → Y.packets.spectrum.catalogue.Term D :=
    fun g ↦ ⟨n,atAut (n:=n) Y.packets π g⟩
  have eq : ({a} : Multiset _) = Finset.univ.val.map b := by
    apply LocalWD.Catalogue.IndependentTraces.same h.traces
    have he := restriction_of_conjugate hτ.satake
    have hf : ∀ᶠ v in cofinite, (((Y.packets.classes F m).finitePart σ).localAt v).unramified :=
      ((Y.packets.classes F m).finitePart σ).finite
    have ht : ∀ᶠ w in cofinite, (((Y.packets.classes D m).finitePart τ).localAt w).unramified :=
      ((Y.packets.classes D m).finitePart τ).finite
    filter_upwards [hb.good,he,above_eventually (K':=D) hf,ht] with w hw hx hy hz
    intro j _
    have hp := Inert.traces_across ((hx hy hz).trans hw) j
    rw [← blockDiagonal'_pow,trace_blockDiagonal'] at hp
    rw [Multiset.map_singleton,Multiset.sum_singleton,Multiset.map_map]
    exact hp
  have he := congrArg Multiset.card eq
  rw [Multiset.card_singleton,Multiset.card_map,Finset.card_val,Finset.card_univ,
    IsGalois.card_aut_eq_finrank] at he
  exact hd.ne he

end CuspOrbit
end Published
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}

theorem Lifts.fixed_by_norm_characters [IsCyclic (D ≃ₐ[F] D)]
    (hy : Y.equivariant) (h : SatakeChoice.Independence Y.system)
    (U : Modulus.Laws Y.packets.spectrum Y.symbols.family.weilSystem)
    (iC : PrimeCyclicChange Y.packets) (B : Global.NormTheorem Y.symbols F)
    (J : FieldView F D) (hp : (finrank F D).Prime)
    {π : (Y.packets.classes D n).Rep} {σ : (Y.packets.classes F m).Rep}
    (hb : Lifts (F:=F) (D:=D) (n:=n) (m:=m) Y.packets π σ)
    (hu : unitary Y.packets.spectrum π)
    (C : ClassChar F) (hk : ∀ a, C.full a = 1 ↔ Global.PrincipalNorm D a) :
    EulerFixed Y.packets.spectrum σ C := by
  by_contra hn
  have ht : C.fin ≠ 1 := fun e ↦ hn (EulerFixed.of_trivial e)
  have hd := Global.order_from_norm B J hp hk ht
  have hs := hb.unitary_of_source hy h U hu
  obtain ⟨τ,hτ⟩ := iC J σ hs hp C hk hd (C.unitary hp.ne_zero hd) hn
  exact hb.no_cuspidal_lift h hp.one_lt τ hτ

end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E327
section




/-! # The Euler polynomial from the full local sum at a split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000
open Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

variable {S : LocalWD.Family F m} {T : LocalWD.Family D n}

omit [IsGalois F D] in
theorem direct_sum_on_frobenius {hs : SplitAt J v}
    {hn : ∀ w : Fibre D v, Primes.norm w.val = Primes.norm v}
    (L : DirectSumAt J T S v hs hn) (hu : (S.localAt v).unramified)
    (z : Fin m → ℂ) (w : Fibre D v) :
    L.iso ((S.raw v).val *ᵥ z) w = (T.raw w.val).val *ᵥ L.iso z w := by
  let a := (LocalWeil.frob (reference w.val))⁻¹
  have hr : (S.localAt v).r (atFibre hs w (hn w) a) = S.raw v :=
    (geometric_in_degree_one J w.prop (hn w) hu).trans
      (geometric_on_unramified hu (reference v).frob).symm
  have h := congrFun (L.weil (atFibre hs w (hn w) a) z) w
  rw [hr,MulEquiv.symm_apply_apply] at h
  exact h

theorem local_polynomial_at_split (E : Arithmetic.{u}) (h : AtEverySplit J T S)
    (hs : SplitAt J v) (hu : (S.localAt v).unramified) (w : Fibre D v) :
    WeakLiftAt T S v w.val := by
  obtain ⟨L⟩ := h v hs (fun u ↦ norm_same E hs u.prop)
  have hd : residuePower F w.val = 1 := residuePower_eq
    (by rw [w.prop,pow_one]; exact norm_same E hs w.prop)
  unfold WeakLiftAt
  rw [hd,pow_one]
  exact SplitAssembly.charpoly_fibre (S.raw v).val (fun u : Fibre D v ↦ (T.raw u.val).val)
    (fibreEquiv E hs w) L.iso (direct_sum_on_frobenius L hu)
end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E328
section




/-! # Restoring the Euler tests at all remaining split primes -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000
open Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

/-- Only primes which do not split completely are tested here. -/
def awayPolynomials (V : Packets.{u}) (J : FieldView F D)
    (π : (V.classes D n).Rep) (σ : (V.classes F m).Rep) : Prop :=
  ∀ᶠ w : Place D in cofinite, ¬ SplitAt J (Reduction.below F w) →
    ((((V.classes F m).finitePart σ).raw (Reduction.below F w)).val ^
      residuePower F w).charpoly = (blockDiagonal' (blocks (n:=n) V F π w)).charpoly

theorem awayPolynomials.all (hy : Y.equivariant) (hm : SatakeChoice.Independence Y.system)
    (E : Arithmetic.{u}) {π : (Y.packets.classes D n).Rep} {σ : (Y.packets.classes F m).Rep}
    (h : awayPolynomials (n:=n) (m:=m) Y.packets J π σ)
    (hs : AtEverySplit J ((Y.packets.classes D n).finitePart π)
      ((Y.packets.classes F m).finitePart σ)) :
    ∀ᶠ w : Place D in cofinite,
      ((((Y.packets.classes F m).finitePart σ).raw (Reduction.below F w)).val ^
        residuePower F w).charpoly = (blockDiagonal' (blocks (n:=n) Y.packets F π w)).charpoly := by
  have hu : ∀ᶠ v in cofinite, (((Y.packets.classes F m).finitePart σ).localAt v).unramified :=
    ((Y.packets.classes F m).finitePart σ).finite
  filter_upwards [h,above_eventually (K':=D) hu,combine (n:=n) hy hm π F] with w hw hw' hc
  by_cases hp : SplitAt J (Reduction.below F w)
  · exact (local_polynomial_at_split E hs hp hw' ⟨w,rfl⟩).trans hc.symm
  · exact hw hp
end CuspOrbit
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E330
section



/-! # The sum at infinity over the extensions of one embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000
open Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

/-- The contribution above one embedding is independent of the
chosen extension of that embedding. -/
theorem extensions_at_one (s : Emb F) (u : Emb D)
    (hu : u.comp (IsScalarTower.toAlgHom ℚ F D) = s)
    (f : Emb D → ℂ) :
    (∑ a : D ≃ₐ[F] D, f (u.comp (a.restrictScalars ℚ).toAlgHom)) =
      ∑ t : Emb D, if t.comp (IsScalarTower.toAlgHom ℚ F D) = s then f t else 0 := by
  choose t ht using fun r : Emb F ↦ extension_of_embedding (D:=D) r
  let l := Function.update t s u
  have hl (r : Emb F) (z : F) : l r (algebraMap F D z) = r z := by
    by_cases h : r = s
    · subst r
      rw [show l s = u from Function.update_self _ _ _]
      exact DFunLike.congr_fun hu z
    · rw [show l r = t r from Function.update_of_ne h _ _]
      exact ht _ _
  rw [← embedding_sum (F:=F) (fun r ↦ if r.comp (IsScalarTower.toAlgHom ℚ F D) = s
    then f r else 0) l hl]
  have he (r : Emb F) (a : D ≃ₐ[F] D) :
      ((l r).comp (a.restrictScalars ℚ).toAlgHom).comp (IsScalarTower.toAlgHom ℚ F D) = r := by
    ext z
    change l r (a (algebraMap F D z)) = r z
    rw [a.commutes,hl]
  simp only [he]
  rw [Fintype.sum_eq_single s]
  · simp only [ite_true,show l s = u from Function.update_self _ _ _]
  · intro r hr
    simp [hr]
end CuspOrbit
end Published
end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar BaseChange.Conjugation Matrix
open Marking.Ambient.Projection DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open SatakeChoice
open scoped Classical

namespace CuspOrbit
variable {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] {J : FieldView F D} {n m : ℕ}
    {V : Packets.{u}} {Y : CuspidalData.{u}}
open PlaceRing LocalWeil LocalWD.SplitPair LocalWD.Parameter.LocalClass
open LocalWD.LinearLabels
variable {v : Place F} {x y : Place D} {E : Arithmetic.{u}}
set_option maxHeartbeats 11200000
open Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

/-- Sum the archimedean factors of the original source over the
extensions of one embedding of the ground field. -/
def archSum (V : Packets.{u}) (π : (V.classes D n).Rep) (σ : (V.classes F m).Rep) : Prop :=
  ∀ (s : Emb F) (w : ℂˣ), Logarithm.total ((V.classes F m).arch σ s) w =
    ∑ t : Emb D, if t.comp (IsScalarTower.toAlgHom ℚ F D) = s
      then Logarithm.total ((V.classes D n).arch π t) w else 0

theorem archSum_iff (hy : Y.equivariant) (hm : SatakeChoice.Independence Y.system)
    {π : (Y.packets.classes D n).Rep} {σ : (Y.packets.classes F m).Rep} :
    archSum (F:=F) (D:=D) (n:=n) (m:=m) Y.packets π σ ↔
      ∀ (t : Emb D) (w : ℂˣ),
        Logarithm.total ((Y.packets.classes F m).arch σ (t.comp (IsScalarTower.toAlgHom ℚ F D))) w =
          ∑ a : D ≃ₐ[F] D, Logarithm.total
            ((Y.packets.classes D n).arch (atAut (n:=n) Y.packets π a) t) w := by
  have hr (t : Emb D) (w : ℂˣ) :=
    (Finset.sum_congr (s₁:=Finset.univ) rfl
      (fun a _ ↦ infinite (n:=n) hy hm π (F:=F) a t w)).trans
      (extensions_at_one _ t rfl (fun z ↦ Logarithm.total ((Y.packets.classes D n).arch π z) w))
  constructor
  · intro h t w
    exact (h _ w).trans (hr t w).symm
  · intro h s w
    obtain ⟨t,ht⟩ := extension_of_embedding (D:=D) s
    have hs : t.comp (IsScalarTower.toAlgHom ℚ F D) = s := AlgHom.ext ht
    exact hs ▸ (h t w).trans (hr t w)
end CuspOrbit
end Published
end BUFM.PositiveBG

end
end
