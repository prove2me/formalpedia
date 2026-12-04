-- Prove2me | Definitions.hex_d2.hex_fc.Def_RectangleTilingsGroupedBoundaryRoomPlacement
-- name    : RectangleTilingsGroupedBoundaryRoomPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:08.336755+00:00
-- url     : https://prove2.me/theorems/d2fc6872-6965-55f8-af00-9b747b66964e
-- title:
--   RectangleTilingsGroupedBoundaryRoomPlacement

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_32.hex_b8.Def_RectangleTilingsBidirectionalNativeRooms
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual source frames determine the native rooms. Sources at the two
movie faces remain fixed. A long phase supplies their normal room; late
guards are imposed only between entire original source frames. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

def boundarySourceCoordinate (C mesh : ℕ) (lo hi f : ℤ) : ℤ :=
  if f < lo + 8 * (C : ℤ) then lo
  else if hi - (mesh : ℤ) ≤ f then hi - (mesh : ℤ)
  else f - 4 * (C : ℤ)



def boundaryNativeBackwards (C mesh : ℕ) (lo p : ℤ) : Bool :=
  decide (lo + 2 * (mesh : ℤ) + 4 * (C : ℤ) ≤ p)



def boundaryNativeStart (B : HalfOpenLatticeBox 3) (mesh : ℕ) (upper : Bool) : ℤ :=
  if upper then B.upper 0 - (mesh : ℤ) else B.lower 0

structure BoundaryNativeRoomGeometry (C mesh : ℕ) (B : HalfOpenLatticeBox 3)
    (F : HalfOpenLatticeBox 2) (upper : Bool) (p : Site 2) (backwards : Bool) : Prop where
  frame_inside : F.IsNestedIn (square mesh p)
  inside : (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).IsNestedIn B
  lower_clear : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j = B.lower j ∨
    4 * (C : ℤ) ≤ (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j - B.lower j
  upper_clear : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j = B.upper j ∨
    4 * (C : ℤ) ≤ B.upper j - (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j
  widths : ∀ j, (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j -
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j =
    if j = 1 then 3 * (mesh : ℤ) else (mesh : ℤ)
  expansion : ∀ j : Fin 2,
    F.lower j - 3 * (mesh : ℤ) ≤
      (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).lower j.succ ∧
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).upper j.succ ≤ F.upper j + 3 * (mesh : ℤ)
  free_end : if upper then B.lower 0 < boundaryNativeStart B mesh upper
    else boundaryNativeStart B mesh upper + (mesh : ℤ) < B.upper 0



namespace BoundaryNativeRoomGeometry

variable {C mesh : ℕ} {B : HalfOpenLatticeBox 3} {F : HalfOpenLatticeBox 2}
  {upper : Bool} {p : Site 2} {backwards : Bool}







end BoundaryNativeRoomGeometry





end ContinuousRectangleTilings


