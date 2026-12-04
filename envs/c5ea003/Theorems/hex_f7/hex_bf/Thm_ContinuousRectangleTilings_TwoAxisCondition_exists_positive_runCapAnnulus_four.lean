-- Prove2me | Theorems.hex_f7.hex_bf.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positive_runCapAnnulus_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positive_runCapAnnulus_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:57:41.229487+00:00
-- url     : https://prove2.me/theorems/f7bff4c9-0a8c-5f6f-abe9-315a21253d6f
-- title:
--   A positive run-cap annulus with two periodic outer sides
-- statement:
--   Given nested projected boxes, an inner box with all three side lengths divisible by the common period, and an outer box with divisible transverse sides, the theorem gives a positive tiling of their extruded difference. The height and the nonzero enlargement gaps and inner widths must meet the uniform cutoff.
-- source:
--   Lean project Theorems/RectangleTilingsRunCapAnnulus.lean, lines 48–184. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and long-hole endpoint geometry (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore the protected annulus around an entire all-period run wrapper
through a cap of arbitrary fat height. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positive_runCapAnnulus_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (movie : Fin 4) (start : ℤ) (height : ℕ) (normal : Fin 3)
      (outer inner : HalfOpenLatticeBox 3),
      cutoff ≤ height → inner.IsNestedIn outer →
      (∀ i, (cutoff : ℤ) ≤ inner.upper i - inner.lower i) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      (∀ i, (M : ℤ) ∣ inner.upper i - inner.lower i) →
      (∀ i ≠ normal, (M : ℤ) ∣ outer.upper i - outer.lower i) →
      FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by sorry
