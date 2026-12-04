-- Prove2me | Theorems.hex_50.hex_58.Thm_ContinuousRectangleTilings_exists_longHoleEnclosure_separate_padding
-- name    : ContinuousRectangleTilings.exists_longHoleEnclosure_separate_padding
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:49.179998+00:00
-- url     : https://prove2.me/theorems/5058994a-815e-5702-8d15-afc8025f228e
-- title:
--   Independent transverse and movie padding for a long hole
-- statement:
--   For a physical hole in a three-dimensional ambient box, construct an enclosure with the exact prescribed movie-axis cuts. Its other widths are period-divisible and have a bounded loss. The movie and transverse wall margins use separate padding parameters, and each axis has the required total clearance.
-- source:
--   Lean project Theorems/RectangleTilingsLongHoleEnclosure.lean, lines 122–231. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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

theorem ContinuousRectangleTilings.exists_longHoleEnclosure_separate_padding
    (ambient physical : HalfOpenLatticeBox 3) (movie : Fin 3) (M : ℕ+)
    (basePadding moviePadding margin bound : ℕ) (start finish : ℤ)
    (hPhysical : physical.IsNestedIn ambient)
    (hBound : ∀ j, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hWide : ∀ j ≠ movie, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ movie,
      (physical.lower j = ambient.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j))
    (hLower : ambient.lower movie ≤ start ∧
      (start = physical.lower movie ∨ start + (moviePadding : ℤ) ≤ physical.lower movie))
    (hUpper : physical.upper movie + (moviePadding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie) :
    ∃ E : HalfOpenLatticeBox 3,
      let pad j := if j = movie then moviePadding else basePadding
      E.IsNestedIn ambient ∧ physical.IsNestedIn E ∧
      E.lower movie = start ∧ E.upper movie = finish ∧
      (∀ j ≠ movie, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ movie, E.upper j - E.lower j ≤ ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j = E.lower j ∨ (pad j : ℤ) ≤ physical.lower j - E.lower j) ∧
        (physical.upper j = E.upper j ∨ (pad j : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, (pad j : ℤ) ≤ (physical.lower j - E.lower j) + (E.upper j - physical.upper j)) := by sorry
