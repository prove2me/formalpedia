-- Prove2me | Theorems.hex_45.hex_4c.Thm_ContinuousRectangleTilings_exists_periodicLaneEnclosure
-- name    : ContinuousRectangleTilings.exists_periodicLaneEnclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:38:23.818055+00:00
-- url     : https://prove2.me/theorems/454c93bf-756d-5317-be03-13de00a05641
-- title:
--   Periodic enclosure of a lane with its exact normal span
-- statement:
--   A periodic native lane with bounded short sides has an ambient enclosure with period-divisible widths. The enclosure keeps both original normal endpoints, bounds expansion using only the short-side width and padding, and retains the prescribed alternatives at the transverse ambient walls.
-- source:
--   Lean project Theorems/RectangleTilingsPeriodicLaneEnclosure.lean, lines 15–158. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! All-period enclosures and positive shells for genuinely one-period lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open StationaryColumnCollar

theorem ContinuousRectangleTilings.exists_periodicLaneEnclosure (ambient physical : HalfOpenLatticeBox 3)
    (normal : Fin 3) (M : ℕ+) (padding margin bound : ℕ) (hBoundPositive : 0 < bound)
    (hPhysical : physical.IsNestedIn ambient)
    (hNormalPeriod : (M : ℤ) ∣ physical.upper normal - physical.lower normal)
    (hBound : ∀ j ≠ normal, physical.upper j - physical.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j ≠ normal, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hGap : ∀ j ≠ normal,
      (physical.lower j = ambient.lower j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ ((padding + (M : ℕ) + margin : ℕ) : ℤ) ≤
        ambient.upper j - physical.upper j)) :
    ∃ E : HalfOpenLatticeBox 3, physical.IsNestedIn E ∧ E.IsNestedIn ambient ∧
      E.lower normal = physical.lower normal ∧ E.upper normal = physical.upper normal ∧
      (∀ j, (M : ℤ) ∣ E.upper j - E.lower j) ∧
      (∀ j ≠ normal, E.upper j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, (physical.lower j - E.lower j = 0 ∨ (padding : ℤ) ≤ physical.lower j - E.lower j) ∧
        (E.upper j - physical.upper j = 0 ∨ (padding : ℤ) ≤ E.upper j - physical.upper j)) ∧
      (∀ j, physical.lower j - E.lower j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ) ∧
        E.upper j - physical.upper j ≤ ((bound + 2 * padding + (M : ℕ) : ℕ) : ℤ)) ∧
      (∀ j ≠ normal,
        (E.lower j = ambient.lower j ∨ (margin : ℤ) ≤ E.lower j - ambient.lower j) ∧
        (E.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - E.upper j)) := by sorry
