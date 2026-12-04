-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortStageCertificate.assemble_arrayStage_with_readback
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:19.865234+00:00
-- url     : https://prove2.me/submissions/1c3b84f4-ef97-4fa3-a806-6529ba1d4321

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed
import Theorems.hex_18.hex_03.Thm_ContinuousRectangleTilings_literalCohortConverters_assemble

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Positive replacements of physically placed rows at one literal height. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}













theorem row_literalTail_eq {n k : ℕ} (i : Fin 4) (scale height : ℕ) (start : ℤ)
    (a : Fin n → Atom P) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height) :
    literalTailRegion i (start + (k : ℤ)) (start + (height : ℤ)) (arrayRowBase i scale a) =
      arrayOutputTail Finset.univ i scale start height a := by
  simp only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk,
    Int.toNat_natCast, arrayRowBase, extrudedRegion_biUnion, arrayOutputTail, hHeight]















end ContinuousRectangleTilings.ProjectedArray

end

/-! Disjoint literal cohorts share one common transport interval. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







/-- Add back the genuine carrier-prefill region of the input overlay.
The original physical holes and declared outputs remain omitted. -/
theorem literalCohortConverter_assemble_absorption {d : ℕ} {P : Finset (Box d)}
    {stage physical prefill output : Finset (Site d)}
    (hp : prefill ⊆ stage) (hSep : Disjoint prefill (physical ∪ output))
    (hPrefab : FiniteRegionTiling P prefill)
    (hStage : FiniteRegionTiling P (stage \ ((physical ∪ prefill) ∪ output))) :
    FiniteRegionTiling P (stage \ (physical ∪ output)) := by
  have hD : Disjoint (stage \ ((physical ∪ prefill) ∪ output)) prefill := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have he : (stage \ ((physical ∪ prefill) ∪ output)) ∪ prefill = stage \ (physical ∪ output) := by
    ext u
    have h₁ := @hp u
    have h₂ : u ∈ prefill → u ∉ physical ∪ output := fun h hr =>
      Finset.disjoint_left.mp hSep h hr
    simp only [Finset.mem_union, Finset.mem_sdiff] at h₂ ⊢
    tauto
  simpa only [he] using hStage.union hPrefab hD

end ContinuousRectangleTilings

end

/-! Close a physical event band around its actual array inventory and top ports. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray





/-- Assemble different literal cohort cuts on one periodic transport
band. The genuine carrier prefill is restored. The physical holes
and every open port remain literal reserves, and the array boundary
retains the given atoms at their individual original heights. -/
theorem LiteralCohortStageCertificate.assemble_arrayStage_with_readback_p2mProof_2fc866350c14 {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4))
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ A : ArrayBoundary P movie scale,
      Nonempty (LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧
        A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by
  classical
  intro ports
  let row (c : κ) := arrayRowBase movie scale (a c)
  let before (c : κ) := literalPrefixRegion movie start (cut c) (input c)
  let after (c : κ) := literalTailRegion movie (cut c) (start + (height : ℤ)) (row c)
  let exit (c : κ) := (C c).ports
  let prefixes := Finset.univ.biUnion before
  let tails := Finset.univ.biUnion after
  let full := extrudedRegion movie start height base
  let zone (c : κ) := extrudedRegion movie start height (arena c)
  let stopped := extrudedRegion movie start height parked
  have hLedger' : physical ∪ prefill = stopped ∪ prefixes := hLedger
  have hFront (c : κ) : ((cut c - start).toNat : ℤ) = cut c - start :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.1)
  have hRear (c : κ) : ((start + (height : ℤ) - cut c).toNat : ℤ) = start + (height : ℤ) - cut c :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (C c).cutFits.2)
  have hFrontFit (c : κ) : (cut c - start).toNat ≤ height := by
    apply Int.ofNat_le.mp
    rw [hFront c]
    have h := (C c).cutFits.2
    omega
  have hBefore (c : κ) {u : Site 4} (hu : u ∈ before c) :
      u ∈ zone c ∧ u movie < cut c := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp hu
    rw [hFront c] at h
    have hc := (C c).cutFits.2
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr ⟨h.1, by omega, (C c).inputFits h.2.2⟩, by omega⟩
  have hAfter (c : κ) {u : Site 4} (hu : u ∈ after c) : u ∈ zone c ∧ cut c ≤ u movie := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp hu
    rw [hRear c] at h
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr
      ⟨(C c).cutFits.1.trans h.1, by omega, (C c).arrayFits h.2.2⟩, h.1⟩
  have hExit (c : κ) {u : Site 4} (hu : u ∈ exit c) : u ∈ zone c ∧ cut c ≤ u movie := by
    have h := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)
    rw [hRear c] at h
    exact ⟨(mem_extrudedRegion _ _ _ _ u).mpr
      ⟨(C c).cutFits.1.trans h.1, by omega, (Finset.mem_sdiff.mp h.2.2).1⟩, h.1⟩
  have hZone (c : κ) : zone c ⊆ full := by
    intro u hu
    obtain ⟨hlo, hhi, hu⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp (hIn c hu)).1⟩
  have hZonePair : Pairwise fun c d => Disjoint (zone c) (zone d) :=
    fun c d he => extrudedRegion_disjoint movie start height (hPair he)
  have hZonePark (c : κ) : Disjoint (zone c) stopped :=
    extrudedRegion_disjoint movie start height (Finset.sdiff_disjoint.mono_left (hIn c))
  have hExitPair : Pairwise fun c d => Disjoint (exit c) (exit d) :=
    fun c d he => (hZonePair he).mono (fun _ h => (hExit c h).1) (fun _ h => (hExit d h).1)
  have hClear : Disjoint (stopped ∪ prefixes) (tails ∪ ports) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c, hc, hSide⟩ : ∃ c, u ∈ zone c ∧ cut c ≤ u movie := by
      rcases Finset.mem_union.mp hv with ht | he
      · obtain ⟨c, _, ht⟩ := Finset.mem_biUnion.mp ht
        exact ⟨c, hAfter c ht⟩
      · obtain ⟨c, _, he⟩ := Finset.mem_biUnion.mp he
        exact ⟨c, hExit c he⟩
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.disjoint_left.mp (hZonePark c) hc h
    · obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hd, hBeforeCut⟩ := hBefore d h
      by_cases he : c = d
      · subst d
        omega
      · exact Finset.disjoint_left.mp (hZonePair he) hc hd
  have hExitTails : Disjoint ports tails := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨d, _, hv⟩ := Finset.mem_biUnion.mp hv
    by_cases he : c = d
    · subst d
      have hp := (mem_extrudedRegion _ _ _ _ u).mp ((C c).portsContained hu)
      exact (Finset.mem_sdiff.mp hp.2.2).2 ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
    · exact Finset.disjoint_left.mp (hZonePair he) (hExit c hu).1 (hAfter d hv).1
  let J := Σ c : κ, Fin (count c)
  let atoms (j : J) := a j.1 j.2
  have hAtomBase (c : κ) (j : Fin (count c)) :
      (arrayFootprint movie (a c j) scale).finsetCells ⊆ arena c := by
    intro u hu
    exact (C c).arrayFits (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩)
  have hAtoms : Pairwise fun j k : J =>
      Disjoint (arrayFootprint movie (atoms j) scale).finsetCells (arrayFootprint movie (atoms k) scale).finsetCells := by
    rintro ⟨c, j⟩ ⟨d, k⟩ hn
    by_cases he : c = d
    · subst d
      exact (C c).arrayDisjoint (fun eq => hn (congrArg (Sigma.mk c) eq))
    · exact (hPair he).mono (hAtomBase c j) (hAtomBase d k)
  obtain ⟨A, _, hAtom, _, hAbove, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset J) atoms hScale
      (fun {_} _ {_} _ he => hAtoms he)
  have hFits : A.Fits base height := by
    intro p hp
    obtain ⟨⟨c, j⟩, _, hEq⟩ := hRead p hp
    have ht := (C c).arrayHeight j
    exact ⟨(congrArg Atom.height hEq).trans_le (ht.trans_le (hFrontFit c)), by
      rw [hEq]
      exact (hAtomBase c j).trans ((hIn c).trans Finset.sdiff_subset)⟩
  have hEachTail (c : κ) : after c = arrayOutputTail Finset.univ movie scale start height (a c) := by
    have h := row_literalTail_eq movie scale height start (a c) (C c).arrayHeight (hFrontFit c)
    have he : start + ((cut c - start).toNat : ℤ) = cut c := by rw [hFront c]; omega
    rwa [he] at h
  have hTailRead : A.above start height = tails := by
    rw [hAbove start height]
    change _ = Finset.univ.biUnion after
    have h : (Finset.univ : Finset κ).biUnion after =
        Finset.univ.biUnion (fun c => arrayOutputTail Finset.univ movie scale start height (a c)) :=
      Finset.biUnion_congr rfl (fun c _ => hEachTail c)
    rw [h]
    ext u
    simp only [arrayOutputTail, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.1, j.2, hj⟩, fun ⟨c, j, hj⟩ => ⟨⟨c, j⟩, hj⟩⟩
  have hPiece := literalCohortConverters_assemble movie start height Finset.univ (base \ parked)
    arena input row cut exit (fun c _ => hIn c) (fun _ _ _ _ h => hPair h)
    (fun c _ => (C c).inputFits) (fun c _ => (C c).arrayFits) (fun c _ => (C c).cutFits)
    (fun c _ _ h => (hExit c h).1) hRepeat hExterior (fun c _ => (C c).positive)
  have hCombine : (Finset.univ.biUnion fun c => (before c ∪ after c) ∪ exit c) = prefixes ∪ (tails ∪ ports) := by
    ext u
    simp only [prefixes, tails, ports, exit, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      exists_or, or_assoc]
  change FiniteRegionTiling P (extrudedRegion movie start height (base \ parked) \
    Finset.univ.biUnion fun c => (before c ∪ after c) ∪ exit c) at hPiece
  rw [extrudedRegion_sdiff_set, sdiff_sdiff, hCombine] at hPiece
  change FiniteRegionTiling P (full \ (stopped ∪ (prefixes ∪ (tails ∪ ports)))) at hPiece
  rw [← Finset.union_assoc, ← hLedger'] at hPiece
  have hRemoved : physical ∪ prefill ⊆ full := by
    rw [hLedger']
    apply Finset.union_subset
    · intro u hu
      obtain ⟨hlo, hhi, h⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
      exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hlo, hhi, hPark h⟩
    · intro u hu
      obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact hZone c (hBefore c hu).1
  have hOldOut : Disjoint (physical ∪ prefill) (tails ∪ ports) := by rwa [hLedger']
  have hTiled := literalCohortConverter_assemble_absorption
    (Finset.subset_union_right.trans hRemoved)
    (Finset.disjoint_union_right.mpr ⟨hPrefillClear, hOldOut.mono_left Finset.subset_union_right⟩)
    hPrefill hPiece
  have hPortSub : ports ⊆ full := by
    intro u hu
    obtain ⟨c, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact hZone c (hExit c hu).1
  have hEmpty : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  refine ⟨A, ⟨LiteralMoviePorts.biUnion exit (fun c => (C c).streams) hExitPair⟩,
    fun c j => hAtom ⟨c, j⟩ (Finset.mem_univ _), ?_, by simp [ArrayBoundary.Fits, ArrayBoundary.empty],
    hFits, Finset.union_subset (Finset.subset_union_left.trans hRemoved) hPortSub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨c, j⟩, _, h⟩ := hRead p hp
    exact ⟨c, j, h⟩
  · rw [hEmpty]
    simp
  · rw [hEmpty, hTailRead, Finset.empty_union]
    exact Finset.disjoint_union_left.mpr
      ⟨hOldOut.mono Finset.subset_union_left Finset.subset_union_left, hExitTails⟩
  · rw [hEmpty, hTailRead, Finset.empty_union]
    simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hTiled





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortStageCertificate.assemble_arrayStage_with_readback_p2mProof_2fc866350c14 := @ContinuousRectangleTilings.LiteralCohortStageCertificate.assemble_arrayStage_with_readback_p2mProof_2fc866350c14
