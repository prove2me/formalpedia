-- Prove2me | Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
-- name    : RectangleTilingsOpenCornerExitExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:09:26.749578+00:00
-- url     : https://prove2.me/theorems/ccd6534e-a539-5ea9-9e6e-d7aafd921420
-- title:
--   RectangleTilingsOpenCornerExitExterior

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

inductive OpenCornerExteriorMode
  | parked
  | ending
  | startingParked
  | startAndEnd

namespace OpenCornerExteriorMode

def obstacleBoxes (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) : Fin 3 → HalfOpenLatticeBox 3 :=
  let A := openCornerArenas a s f L
  let empty := openCornerHull a s 0
  match mode with
  | .parked => ![A.footprint, empty, empty]
  | .ending => ![A.fArena, empty, empty]
  | .startingParked => ![A.carrier, A.gArm, empty]
  | .startAndEnd => ![A.fArena, A.gCell 0, A.gCell 1]

def nativeObstacle (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) : Finset (Site 3) :=
  Finset.univ.biUnion fun t => (mode.obstacleBoxes a s f L t).finsetCells























def hasExit (mode : OpenCornerExteriorMode) (axis : Fin 3) : Prop :=
  match mode with
  | .parked => False
  | .ending => axis = 0
  | .startingParked => axis = 1
  | .startAndEnd => axis = 0 ∨ axis = 1

theorem hasExit_ne_vertical {mode : OpenCornerExteriorMode} {i : Fin 3} (h : mode.hasExit i) : i ≠ 2 := by
  cases mode <;> simp_all [hasExit]
  all_goals grind



end OpenCornerExteriorMode

def localExitBox (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hi : Site 3) (axis : Fin 3) (q : Fin 3 → ℕ) (T : ℕ) (margin : ℤ) : HalfOpenLatticeBox 3 :=
  openCornerBox a s (fun j => if j = axis then (openCornerReach f L j : ℤ) else (q j : ℤ) - margin)
    (fun j => if j = axis then hi j else (q j : ℤ) + 3 * (T : ℤ) + margin)





















def physicalChartCut (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (u : ℤ) : ℤ :=
  if s j then a j - u else a j + u













/-- Endpoints of the ambient written as planes in the reflected open-corner coordinates. -/
def openCornerAmbientLo (a : Site 3) (s : Fin 3 → Bool) (A : HalfOpenLatticeBox 3) : Site 3 :=
  fun j => if s j then a j - A.upper j else A.lower j - a j

def openCornerAmbientHi (a : Site 3) (s : Fin 3 → Bool) (A : HalfOpenLatticeBox 3) : Site 3 :=
  fun j => if s j then a j - A.lower j else A.upper j - a j









end ContinuousRectangleTilings


