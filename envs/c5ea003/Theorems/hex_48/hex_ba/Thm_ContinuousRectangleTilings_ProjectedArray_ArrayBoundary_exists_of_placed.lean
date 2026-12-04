-- Prove2me | Theorems.hex_48.hex_ba.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_exists_of_placed
-- name    : ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.exists_of_placed
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:56:50.29367+00:00
-- url     : https://prove2.me/theorems/48ba9461-ad02-5a87-8af3-63948bf86a85
-- title:
--   An array boundary retaining a finite table of placed atoms
-- statement:
--   For a positively scaled family of atoms with disjoint projected footprints, the theorem constructs an array boundary with the same number of carriers. Every literal atom occurs with its original tile and anchor key, and the input prefix and output tail unions are exactly those of the original placed table.
-- source:
--   Lean project Theorems/RectangleTilingsLiteralArrayStages.lean, lines 94–165. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Phase-matched composition of literal four-dimensional array stages. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray





section
namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.exists_of_placed {ι : Type*} (I : Finset ι) (arrays : ι → Atom P) (hScale : 0 < scale)
    (hSep : (I : Set ι).PairwiseDisjoint (fun p => (arrayFootprint movie (arrays p) scale).finsetCells)) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = I.card ∧
      (∀ p ∈ I, ((arrays p).tile, (arrays p).anchor) ∈ A.carriers ∧
        A.atom ((arrays p).tile, (arrays p).anchor) = arrays p) ∧
      (∀ start, A.below start = arrayInputPrefix I movie scale start arrays) ∧
      (∀ start H, A.above start H = arrayOutputTail I movie scale start H arrays) ∧
      (∀ p ∈ A.carriers, ∃ j ∈ I, A.atom p = arrays j) := by sorry
