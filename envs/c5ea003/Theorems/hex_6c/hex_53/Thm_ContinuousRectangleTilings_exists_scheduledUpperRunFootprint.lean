-- Prove2me | Theorems.hex_6c.hex_53.Thm_ContinuousRectangleTilings_exists_scheduledUpperRunFootprint
-- name    : ContinuousRectangleTilings.exists_scheduledUpperRunFootprint
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:04:01.553946+00:00
-- url     : https://prove2.me/theorems/6c535898-30a9-5779-91f8-18b00485486e
-- title:
--   An upper scheduled footprint for a base run
-- statement:
--   Let a base run with normal distinct from the movie axis meet the stated directional and band conditions. If its scheduled interval fits with the given terminal padding, it has a scheduled footprint within the prescribed size budget. Its projection contains the old hole and has the required padding, including at the upper exit.
-- source:
--   Lean project Theorems/RectangleTilingsScheduledUpperRunFootprint.lean, lines 13–109.

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Select an actual cap-extended event footprint and retain its
quantitative projected enclosure margins for a split source export. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_scheduledUpperRunFootprint
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    (M : ℕ+) {minimum bound clearance : ℕ}
    (hGeom : DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hn))
    (hWide : ∀ j ≠ normal, j ≠ movie → (bound : ℤ) < A.upper j - A.lower j)
    (bottom top basePadding moviePadding margin : ℕ) (band : EventInterval)
    (hClear : basePadding + (M : ℕ) + margin ≤ clearance) :
    let start := directionalRunWindowLower A B movie band
    let finish := directionalRunWindowUpper A B movie band
    A.lower movie ≤ start → finish ≤ A.upper movie →
    runBandLower A movie bottom band ≤ start → finish ≤ runBandUpper A movie top band →
    (start = B.lower movie ∨ start + (moviePadding : ℤ) ≤ B.lower movie) →
    B.upper movie + (moviePadding : ℤ) ≤ finish →
    ∃ (F : ScheduledRunFootprint A B movie normal M bottom top (bound + 2 * basePadding + (M : ℕ)) band)
      (exit : Fin 3), normal.succAbove exit = movie ∧
      let H := projectedLatticeBox B normal
      let E := projectedLatticeBox F.reserve normal
      let pad (j : Fin 3) := if j = exit then moviePadding else basePadding
      H.IsNestedIn E ∧
      (∀ j, (H.lower j = E.lower j ∨ (pad j : ℤ) ≤ H.lower j - E.lower j) ∧
        (H.upper j = E.upper j ∨ (pad j : ℤ) ≤ E.upper j - H.upper j)) ∧
      (∀ j, (pad j : ℤ) ≤ (H.lower j - E.lower j) + (E.upper j - H.upper j)) ∧
      H.upper exit + (moviePadding : ℤ) ≤ E.upper exit := by sorry
