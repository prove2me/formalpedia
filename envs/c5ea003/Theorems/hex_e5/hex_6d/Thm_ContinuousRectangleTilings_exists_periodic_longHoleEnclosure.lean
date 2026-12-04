-- Prove2me | Theorems.hex_e5.hex_6d.Thm_ContinuousRectangleTilings_exists_periodic_longHoleEnclosure
-- name    : ContinuousRectangleTilings.exists_periodic_longHoleEnclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:52:29.304057+00:00
-- url     : https://prove2.me/theorems/e56d60ab-756a-5aff-9bf1-db0cf91b106f
-- title:
--   A periodic projected enclosure with prescribed movie faces
-- statement:
--   Given the original projected hole, clearance from the ambient walls and suitable movie endpoints, the theorem gives a nested enclosure with those exact movie faces. The transverse side lengths are bounded period multiples and the prescribed margins hold except at literal contacts.
-- source:
--   Lean project Theorems/RectangleTilingsLongHoleEnclosure.lean, lines 14–120. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Fit a base run in a literal event band with all-period base enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open StationaryColumnCollar

theorem ContinuousRectangleTilings.exists_periodic_longHoleEnclosure
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (padding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hTimeLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (padding : ℤ) ≤ physical.lower movie))
    (hTimeUpper : physical.upper movie + (padding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (padding : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by sorry
