-- Prove2me | Theorems.hex_d6.hex_6d.Thm_ContinuousRectangleTilings_DirectionalHoleAdmissible_exists_baseRun_split_with_normal_buffer
-- name    : ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_baseRun_split_with_normal_buffer
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:01:39.892117+00:00
-- url     : https://prove2.me/theorems/d66dc148-63c8-5de9-89a4-7a712edbf6eb
-- title:
--   Splitting a long admissible base run at a buffered period cut
-- statement:
--   An admissible base run with sufficiently long normal span has a cut in its original period class. The cut leaves the required buffer on both sides within the run, and the two disjoint normal slabs are still admissible in the original ambient box and cover exactly the original run.
-- source:
--   Lean project Theorems/RectangleTilingsNearFullBaseRunSplit.lean, lines 10–93. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Use the same period-correct split when bounded padding near two
opposite walls could otherwise make one continuing carrier span both. -/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings.DirectionalHoleAdmissible
end ContinuousRectangleTilings.DirectionalHoleAdmissible
open ContinuousRectangleTilings
open ContinuousRectangleTilings.DirectionalHoleAdmissible

theorem ContinuousRectangleTilings.DirectionalHoleAdmissible.exists_baseRun_split_with_normal_buffer
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    {M g0 bound gap buffer : ℕ}
    (hM : 0 < M) (hb : 0 < buffer)
    (H : DirectionalHoleAdmissible A B movie M g0 bound gap (.baseRun normal hn))
    (hSpace : 2 * (max g0 buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal) :
    ∃ cut : ℤ, let left := B.axisSlab normal (B.lower normal) cut
      let right := B.axisSlab normal cut (B.upper normal)
      cut ≡ B.lower normal [ZMOD (M : ℤ)] ∧
      (buffer : ℤ) ≤ B.upper normal - cut ∧ (buffer : ℤ) ≤ cut - B.lower normal ∧
      DirectionalHoleAdmissible A left movie M g0 bound gap (.baseRun normal hn) ∧
      DirectionalHoleAdmissible A right movie M g0 bound gap (.baseRun normal hn) ∧
      Disjoint left.finsetCells right.finsetCells ∧
      left.finsetCells ∪ right.finsetCells = B.finsetCells := by sorry
