-- Prove2me | Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
-- name    : RectangleTilingsNativeCapAnnulus
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:42:59.1729+00:00
-- url     : https://prove2.me/theorems/321c68cf-932e-548b-a3cd-b810bc215997
-- title:
--   RectangleTilingsNativeCapAnnulus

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition

/-! A cap annulus around one unchanged native escape has bounded complexity.
Its depth and emitting aperture do not depend on the number of native rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

def nativeCapObstacle (start : ℤ) (height mesh : ℕ)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (k : TerminalEscapePartition.Index) : HalfOpenLatticeBox 3 :=
  tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y k)

def nativeCapAnnulus (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : Finset (Site 3) :=
  tailPrismCells start height (exterior mesh T E q y)















end ContinuousRectangleTilings


