-- Prove2me | Theorems.hex_c5.hex_fe.Thm_ContinuousRectangleTilings_LongRunExportAt_join_splitExports
-- name    : ContinuousRectangleTilings.LongRunExportAt.join_splitExports
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:14:43.498495+00:00
-- url     : https://prove2.me/theorems/c5fe88cf-aa37-5ef2-8acb-402754827675
-- title:
--   Joining periodic exports of a split long run
-- statement:
--   Adjacent positive export wrappers of two positive periodic segments of one long run join to a positive wrapper of the full run. The resulting port family has at most twice the per-segment bound and retains positive periodic normal spans and the same projected exit face.
-- source:
--   Lean project Theorems/RectangleTilingsSplitLongRunJoin.lean, lines 13–139. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble both positive halves while preserving the single original
physical region and the actual transverse separation of their exports. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

section
namespace ContinuousRectangleTilings.LongRunExportAt
end ContinuousRectangleTilings.LongRunExportAt
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LongRunExportAt

theorem ContinuousRectangleTilings.LongRunExportAt.join_splitExports {P : Finset (Box 4)} {normal : Fin 4} {B physical : HalfOpenLatticeBox 3}
    {exit : Fin 3} {start : ℤ} {left right a K : ℕ}
    (L : LongRunExportAt P normal B physical exit start left a K)
    (R : LongRunExportAt P normal B physical exit (start + (left : ℤ)) right a K)
    (M : ℕ) (hLP : M ∣ left) (hRP : M ∣ right) (hLeft : 0 < left) (hRight : 0 < right) :
    let idx := Fin L.count ⊕ Fin R.count
    let ports := Sum.elim L.port R.port
    let old := extrudedRegion normal start (left + right) physical.finsetCells
    let full := extrudedRegion normal start (left + right) B.finsetCells
    let reserved := (Finset.univ : Finset idx).biUnion fun p => (ports p).finsetCells
    (Fintype.card idx ≤ 2 * K) ∧
    (∀ p : idx, start ≤ (ports p).lower normal ∧ (ports p).lower normal < (ports p).upper normal ∧
      (ports p).upper normal ≤ start + ((left + right : ℕ) : ℤ) ∧
      (M : ℤ) ∣ (ports p).upper normal - (ports p).lower normal) ∧
    (∀ p : idx, (ports p).upper (normal.succAbove exit) = B.upper exit ∧
      ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
    Pairwise (fun p q : idx => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
    Disjoint old reserved ∧ old ∪ reserved ⊆ full ∧
    FiniteRegionTiling P (full \ (old ∪ reserved)) := by sorry
