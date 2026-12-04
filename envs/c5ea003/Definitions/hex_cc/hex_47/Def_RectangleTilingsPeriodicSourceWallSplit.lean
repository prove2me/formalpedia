-- Prove2me | Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
-- name    : RectangleTilingsPeriodicSourceWallSplit
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:00:50.677648+00:00
-- url     : https://prove2.me/theorems/cc473011-e237-5c44-b3a5-f414161a33e7
-- title:
--   RectangleTilingsPeriodicSourceWallSplit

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
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_fc.hex_c9.Def_RectangleTilingsPeriodicSourcePrimitiveSplit
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Literal periodic splits keep wall contacts and protect every new endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def HalfOpenLatticeBox.NormalWallMargins {d : ℕ} (R A : HalfOpenLatticeBox d) (normal : Fin d)
    (margin : ℕ) : Prop :=
  (R.lower normal = A.lower normal ∨ (margin : ℤ) ≤ R.lower normal - A.lower normal) ∧
  (R.upper normal = A.upper normal ∨ (margin : ℤ) ≤ A.upper normal - R.upper normal)

namespace PeriodicSourceSplit



end PeriodicSourceSplit



end ContinuousRectangleTilings


