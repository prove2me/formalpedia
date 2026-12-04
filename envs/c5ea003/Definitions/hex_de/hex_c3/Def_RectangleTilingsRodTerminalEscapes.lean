-- Prove2me | Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
-- name    : RectangleTilingsRodTerminalEscapes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:57:37.427512+00:00
-- url     : https://prove2.me/theorems/dec32811-97c1-51a1-87e6-563a7c67c241
-- title:
--   RectangleTilingsRodTerminalEscapes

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
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Physical terminal escapes among long rods

One construction chooses all actual columns and local three-box escapes.
Their bounded physical neighborhoods inherit channel avoidance and mutual
separation from the original three-dimensional room clearance.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.RodTerminalEscapes

open SparseDetours PrivateColumnPlacement TerminalEscapes

structure EscapeSpec {κ : Type} (I : Finset κ) (T : κ → HalfOpenLatticeBox 2)
    (B : HalfOpenLatticeBox 2) (q : κ → Site 2) (level : κ → ℤ) (N M a gap : ℕ) : Prop where
  near : ∀ t ∈ I, |level t - (T t).lower 1| ≤ reach N M a a gap
  phase : ∀ t ∈ I, Int.ModEq (M : ℤ) (level t) ((T t).lower 1)
  inside : ∀ t ∈ I, ∀ k j, B.lower j ≤ (piece a (T t) (q t) (level t) k).lower j ∧
    (piece a (T t) (q t) (level t) k).upper j ≤ B.upper j
  fat : ∀ t ∈ I, ∀ k j, (a : ℤ) ≤ (piece a (T t) (q t) (level t) k).upper j -
    (piece a (T t) (q t) (level t) k).lower j
  foreign : ∀ t ∈ I, ∀ k s, s ∈ I → s ≠ t →
    (piece a (T t) (q t) (level t) k).SeparatedBy (square a (q s)) gap
  source : ∀ t ∈ I, (T t).finsetCells ⊆ (piece a (T t) (q t) (level t) 0).finsetCells
  target : ∀ t ∈ I, (square a (q t)).finsetCells ⊆ (piece a (T t) (q t) (level t) 2).finsetCells
  band : ∀ t ∈ I, ∀ k, (piece a (T t) (q t) (level t) k).lower 1 ≤ level t ∧
    level t + a ≤ (piece a (T t) (q t) (level t) k).upper 1



def radius (N K M width a gap margin : ℕ) : ℤ :=
  (lookupWidth N (N + K) M width a gap : ℤ) + margin + reach N M a a gap



end ContinuousRectangleTilings.RodTerminalEscapes


