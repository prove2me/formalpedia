-- Prove2me | Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
-- name    : RectangleTilingsTwoSidedCohortGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:27:13.339357+00:00
-- url     : https://prove2.me/theorems/2b946511-a2f8-5904-a583-8a4e4054bddd
-- title:
--   RectangleTilingsTwoSidedCohortGrid

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Finite supports and actual separation for the two-sided cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open PrivateCohortComb RectilinearNetworkSkeleton

variable {n : ℕ} (W : TwoSidedCohortComb n)

def branchGridCells (j : Fin (n + 1)) : Finset (Site 3) :=
  (Finset.Icc (min (W.height j) W.level) (max (W.height j) W.level)).image
    (fun z => wireSite (W.label j) (W.lane j) z) ∪
  (Finset.Icc (min (W.lane j) W.spineY) (max (W.lane j) W.spineY)).image
    (fun y => wireSite (W.label j) y W.level)

def gridCells : Finset (Site 3) :=
  (Finset.univ.biUnion W.branchGridCells) ∪
    (Finset.Icc (W.label 0) (W.label (Fin.last n))).image (fun t => wireSite t W.spineY W.level)













def labels : Finset ℤ := Finset.univ.image W.label







end ContinuousRectangleTilings.TwoSidedCohortComb


