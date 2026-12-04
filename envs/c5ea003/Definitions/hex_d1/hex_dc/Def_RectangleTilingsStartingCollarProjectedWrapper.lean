-- Prove2me | Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
-- name    : RectangleTilingsStartingCollarProjectedWrapper
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:17:00.640008+00:00
-- url     : https://prove2.me/theorems/d1dcfb29-6c88-5732-866a-c3cb6c24e846
-- title:
--   RectangleTilingsStartingCollarProjectedWrapper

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A rectangular projected wrapper for the two free-x collar extensions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

variable (C : StartingColumnCollar)

def freeWrapper : HalfOpenLatticeBox 3 :=
  openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
    0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2 + C.collarWidth 1 : ℕ)

def wrapperRemainder : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      0 (C.footprintWidth 1) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
      (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]







end ContinuousRectangleTilings.StartingColumnCollar


