-- Prove2me | Theorems.hex_66.hex_70.Thm_ContinuousRectangleTilings_ProjectedArray_guardedArrayStripCore_positive_rims
-- name    : ContinuousRectangleTilings.ProjectedArray.guardedArrayStripCore_positive_rims
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:02:34.924846+00:00
-- url     : https://prove2.me/theorems/667052e5-f123-5b01-a947-db00a52ca424
-- title:
--   A positive tiling of the rims of a guarded array strip
-- statement:
--   If the strip widths, rim width and extrusion height are compatible with the common period, the theorem tiles the exact region between a projected array strip and its guarded core using the original four-dimensional palette.
-- source:
--   Lean project Theorems/RectangleTilingsGuardedArrayStripCore.lean, lines 96–163. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_26.hex_0b.Def_RectangleTilingsGuardedArrayStripCore
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Cut periodic guard bands out of an array row and positively restore them
after the interior has emitted its literal ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open HalfOpenLatticeBox

theorem ContinuousRectangleTilings.ProjectedArray.guardedArrayStripCore_positive_rims {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (H : ℕ) (hH : (M : ℕ) ∣ H)
    (B : HalfOpenLatticeBox 3) (axis : Fin 3) (rim : ℕ) (hRim : (M : ℤ) ∣ (rim : ℤ))
    (hB : ∀ j, B.lower j ≤ B.upper j) (hWidth : 2 * (rim : ℤ) ≤ B.upper axis - B.lower axis)
    (hDiv : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion movie start H (B.finsetCells \ (guardedArrayStripCore B axis rim).finsetCells)) := by sorry
