-- Prove2me | Theorems.hex_c5.hex_e0.Thm_ContinuousRectangleTilings_PeriodicSourceSplit_part_normalWallMargins
-- name    : ContinuousRectangleTilings.PeriodicSourceSplit.part_normalWallMargins
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:01:31.822651+00:00
-- url     : https://prove2.me/theorems/c5e0f956-0209-5290-9d57-64a262b795a6
-- title:
--   Normal wall margins of periodic source parts
-- statement:
--   Every retained part of a periodic source split satisfies the original normal wall margin when the requested margin is at most the minimum part width.
-- source:
--   Lean project Theorems/RectangleTilingsPeriodicSourceWallSplit.lean, lines 19–81. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_fc.hex_c9.Def_RectangleTilingsPeriodicSourcePrimitiveSplit
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Literal periodic splits keep wall contacts and protect every new endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings



section
namespace ContinuousRectangleTilings.PeriodicSourceSplit
end ContinuousRectangleTilings.PeriodicSourceSplit
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PeriodicSourceSplit

theorem ContinuousRectangleTilings.PeriodicSourceSplit.part_normalWallMargins {d : ℕ} {A B : HalfOpenLatticeBox d} {normal : Fin d}
    {M minimum buffer margin : ℕ} (Q : PeriodicSourceSplit A B normal M minimum buffer)
    (hA : B.IsNestedIn A) (hB : ∀ j, B.lower j < B.upper j) (hMin : 0 < minimum)
    (hMargin : margin ≤ minimum) (hWall : B.NormalWallMargins A normal margin)
    (s : Bool) (hs : s ∈ Q.sides) : (Q.part s).NormalWallMargins A normal margin := by sorry
