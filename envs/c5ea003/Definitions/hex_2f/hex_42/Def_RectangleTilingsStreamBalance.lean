-- Prove2me | Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
-- name    : RectangleTilingsStreamBalance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:00.322486+00:00
-- url     : https://prove2.me/theorems/2f42a3f3-9267-5a60-9eaf-87c2187254db
-- title:
--   RectangleTilingsStreamBalance

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance

/-!
# Literal slice balance of distinct orientation streams

The transverse coefficients of each literal slice detect only the streams
normal to that slice. Other orientations vanish by the three-dimensional
single-axis annihilator. Arbitrary finite footprints and signed multiplicities
are permitted; no placement or disjointness assumption is needed for this
algebraic separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











/-- The streams of the selected orientation present at the exact integer
height, tested using their given half-open literal intervals. -/
def activeNormalStreams {ι : Type*} (streams : Finset ι) (normal : ι → Fin 4)
    (start : ι → ℤ) (len : ι → ℕ) (j : Fin 4) (z : ℤ) : Finset ι :=
  streams.filter fun r => normal r = j ∧ start r ≤ z ∧ z < start r + (len r : ℤ)







end ContinuousRectangleTilings


