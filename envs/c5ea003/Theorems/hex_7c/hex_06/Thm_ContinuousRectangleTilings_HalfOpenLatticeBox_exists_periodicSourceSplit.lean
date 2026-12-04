-- Prove2me | Theorems.hex_7c.hex_06.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_exists_periodicSourceSplit
-- name    : ContinuousRectangleTilings.HalfOpenLatticeBox.exists_periodicSourceSplit
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:00:50.866487+00:00
-- url     : https://prove2.me/theorems/7c06022a-9a56-5ef1-9bf9-c4bf86b1044f
-- title:
--   Periodic splitting of a source near both normal walls
-- statement:
--   Let a source box be nested in an ambient box. Assume the source width along its normal axis is a multiple of the common period and meets the prescribed size floor. With enough ambient width, it can be partitioned into at most two disjoint boxes, each retaining the transverse bounds and normal phase and clearing one of the two normal walls by the required buffer.
-- source:
--   Lean project Theorems/RectangleTilingsPeriodicSourcePrimitiveSplit.lean, lines 29–141. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_fc.hex_c9.Def_RectangleTilingsPeriodicSourcePrimitiveSplit
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Split any nearly spanning periodic source primitive before it emits
ports. Its actual cells and its normal residue are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.HalfOpenLatticeBox.exists_periodicSourceSplit {d : ℕ} (A B : HalfOpenLatticeBox d)
    (normal : Fin d) (M minimum buffer : ℕ) (hM : 0 < M) (hb : 0 < buffer)
    (hNested : B.IsNestedIn A)
    (hMin : (minimum : ℤ) ≤ B.upper normal - B.lower normal)
    (hPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal)
    (hSpace : 2 * (buffer : ℤ) + 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal) :
    Nonempty (PeriodicSourceSplit A B normal M minimum buffer) := by sorry
