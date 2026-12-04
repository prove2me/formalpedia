-- Prove2me | Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
-- name    : RectangleTilingsTerminalEscapes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:50.2019+00:00
-- url     : https://prove2.me/theorems/b96779e3-073f-5fe4-a092-2c4ea9473ef2
-- title:
--   RectangleTilingsTerminalEscapes

import Mathlib.Tactic.FinCases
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
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours

def sourceLeg (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![T.lower 0, min (T.lower 1) y], ![T.upper 0, max (T.upper 1) (y + a)]⟩

def bridge (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : HalfOpenLatticeBox 2 :=
  ⟨![min (T.lower 0) (q 0), y], ![max (T.upper 0) (q 0 + a), y + a]⟩

def piece (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Fin 3 → HalfOpenLatticeBox 2 :=
  ![sourceLeg a T y, bridge a T q y, CombPlacement.branch a (q 0) (q 1) y]







































end ContinuousRectangleTilings.TerminalEscapes


