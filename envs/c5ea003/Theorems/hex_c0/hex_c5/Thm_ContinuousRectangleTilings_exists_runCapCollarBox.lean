-- Prove2me | Theorems.hex_c0.hex_c5.Thm_ContinuousRectangleTilings_exists_runCapCollarBox
-- name    : ContinuousRectangleTilings.exists_runCapCollarBox
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:22:23.677492+00:00
-- url     : https://prove2.me/theorems/c0c513b3-f9be-5007-9359-504fcbe62f12
-- title:
--   A collar box with prescribed transverse periods
-- statement:
--   Let an inner lattice box with side lengths divisible by $M$ lie inside an ambient box, and fix a normal axis. Suppose every noncontact face has the stated minimum room, with the stronger padding-plus-margin demand on the transverse axes. A period-divisible padding at least the cutoff permits an enclosing box that has period-divisible transverse widths, controlled growth, and the prescribed inner and outer face gaps.
-- source:
--   Lean project Theorems/RectangleTilingsRunCapCollarBox.lean, lines 12–107.

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_runCapCollarBox (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3)
    (M : ℕ+) (cutoff pad margin : ℕ) (hPad : cutoff ≤ pad)
    (hPadPeriod : (M : ℕ) ∣ pad) (hIn : inner.IsNestedIn ambient)
    (hIPer : ∀ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hLow : ∀ j,
      inner.lower j = ambient.lower j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ inner.lower j - ambient.lower j)
    (hHigh : ∀ j,
      inner.upper j = ambient.upper j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ ambient.upper j - inner.upper j) :
    ∃ outer : HalfOpenLatticeBox 3, inner.IsNestedIn outer ∧ outer.IsNestedIn ambient ∧
      (∀ j ≠ normal, (M : ℤ) ∣ outer.upper j - outer.lower j) ∧
      (∀ j, (inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (pad : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (pad : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, inner.lower j - outer.lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
        outer.upper j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (margin : ℤ) ≤ outer.lower j - ambient.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - outer.upper j)) := by sorry
