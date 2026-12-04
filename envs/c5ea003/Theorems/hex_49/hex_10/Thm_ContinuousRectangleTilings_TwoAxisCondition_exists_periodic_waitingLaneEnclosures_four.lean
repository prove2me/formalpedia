-- Prove2me | Theorems.hex_49.hex_10.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_periodic_waitingLaneEnclosures_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:11:55.973221+00:00
-- url     : https://prove2.me/theorems/491073eb-42ce-56cb-af0f-d7e779f2df03
-- title:
--   Positive enclosures for periodic waiting lanes
-- statement:
--   Given separated parked clips with a periodic normal side and the stated width and wall bounds, the theorem produces nested enclosures with a controlled increase on each side. The outer projected clips retain the originals' start and width and are separated by at least six times the clearance parameter plus one. The added shell tiles over every period-multiple waiting slab.
-- source:
--   Lean project Theorems/RectangleTilingsPeriodicWaitingLaneEnclosures.lean, lines 14–205. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual late-clearance waiting lane enclosures and positive restoration. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_periodic_waitingLaneEnclosures_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C bound : ℕ, 0 < C → 0 < bound →
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (raw : ι → PeriodicMovieClip M movie),
    let pad := waitingLanePad M cutoff C
    let reach := waitingLaneReach M cutoff C bound
    (∀ j, ((bound + 2 * cutoff + (M : ℕ) + 2 * (pad + 4 * C) + 1 : ℕ) : ℤ) ≤
      B.upper j - B.lower j) →
    (∀ p ∈ I, (raw p).footprint.IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (raw p).footprint.upper j - (raw p).footprint.lower j) →
    (∀ p ∈ I, ∀ j ≠ (raw p).normal,
      (raw p).footprint.upper j - (raw p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p ∈ I, ∀ j,
      let need : ℕ := if j = (raw p).normal then cutoff else cutoff + (M : ℕ) + pad + 4 * C
      ((raw p).footprint.lower j = B.lower j ∨ (need : ℤ) ≤ (raw p).footprint.lower j - B.lower j) ∧
      ((raw p).footprint.upper j = B.upper j ∨ (need : ℤ) ≤ B.upper j - (raw p).footprint.upper j)) →
    ((I : Set ι).Pairwise fun p q => (raw p).footprint.SeparatedBy (raw q).footprint
      (((6 * C + 1 + 2 * reach : ℕ) : ℤ))) →
    ∃ outer : ι → PeriodicMovieClip M movie,
      (∀ p ∈ I, (raw p).footprint.IsNestedIn (outer p).footprint ∧ (outer p).footprint.IsNestedIn B) ∧
      (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (outer p).footprint.upper j - (outer p).footprint.lower j) ∧
      (∀ p ∈ I, ∀ j,
        ((outer p).footprint.lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (outer p).footprint.lower j - B.lower j) ∧
        ((outer p).footprint.upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (outer p).footprint.upper j)) ∧
      (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo B (outer p).footprint) ∧
      ((I : Set ι).Pairwise fun p q =>
        (outer p).footprint.SeparatedBy (outer q).footprint (6 * (C : ℤ) + 1)) ∧
      (∀ p ∈ I, ∀ j,
        (raw p).footprint.lower j - (outer p).footprint.lower j ≤ (reach : ℤ) ∧
        (outer p).footprint.upper j - (raw p).footprint.upper j ≤ (reach : ℤ)) ∧
      (∀ p ∈ I, (outer p).start = (raw p).start ∧ (outer p).width = (raw p).width) ∧
      (∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height →
        FiniteRegionTiling P (extrudedRegion movie start height
          (I.biUnion fun p => (outer p).footprint.finsetCells \ (raw p).footprint.finsetCells))) := by sorry
