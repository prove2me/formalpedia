-- Prove2me | Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
-- name    : RectangleTilingsSparseRegularEndpointCuts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:26.654484+00:00
-- url     : https://prove2.me/theorems/1e30fc9b-5a9e-5125-8b3b-0cf46b3257c0
-- title:
--   RectangleTilingsSparseRegularEndpointCuts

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid

/-! Sparse fat cuts from literal regular-grid enclosure endpoints. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



def HasRegularEndpoints {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (R : HalfOpenLatticeBox d) : Prop :=
  ∀ j, ∃ lo ≤ regularBoxWidth B j / C, ∃ hi ≤ regularBoxWidth B j / C,
    R.lower j = regularIntervalCut (B.lower j) (regularBoxWidth B j) C lo ∧
      R.upper j = regularIntervalCut (B.lower j) (regularBoxWidth B j) C hi



def sparseRegularEndpointLevels {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox d) (j : Fin d) : Finset ℤ :=
  insert (B.lower j) (insert (B.upper j) (I.image (fun r => (R r).lower j) ∪ I.image (fun r => (R r).upper j)))







end ContinuousRectangleTilings


