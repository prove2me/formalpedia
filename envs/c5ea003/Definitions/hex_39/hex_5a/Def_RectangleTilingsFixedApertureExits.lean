-- Prove2me | Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
-- name    : RectangleTilingsFixedApertureExits
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:54:22.478624+00:00
-- url     : https://prove2.me/theorems/395ae393-29cf-5c99-aad7-1d690a809aa4
-- title:
--   RectangleTilingsFixedApertureExits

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Fixed transverse F/G apertures with independent longitudinal escape budgets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

def openCornerNativeOffset (T fat : ℕ) (axis j : Fin 3) : ℕ :=
  fat + if j = 2 ∧ axis = 1 then 7 * T + fat else 0





/-- Mesh corridor between two labels that agree off the turning axis.
The same physical endpoint planes are used for its inner core. -/
def placedGridBend (T : ℕ) (p q : Site 3) (j : Fin 3) (reverse core : Bool) : HalfOpenLatticeBox 3 :=
  let B := if core then placedGridCore T p else placedGridRoom T p
  let l := if reverse then (placedGridRoom T q).upper j else (placedGridRoom T p).upper j
  let u := if reverse then (placedGridRoom T p).lower j else (placedGridRoom T q).lower j
  B.axisSlab j l u

theorem placedGridBend_roomProfiles (T : ℕ) (p q : Site 3) (j : Fin 3) (s : Bool)
    (hAligned : ∀ k ≠ j, p k = q k) :
    CorridorRoomProfile (placedGridBend T p q j s false) (placedGridBend T p q j s true)
        (placedGridRoom T p) (placedGridCore T p) j (!s) ∧
    CorridorRoomProfile (placedGridBend T p q j s false) (placedGridBend T p q j s true)
        (placedGridRoom T q) (placedGridCore T q) j s := by
  constructor <;> constructor
  · cases s <;> simp [placedGridBend, HalfOpenLatticeBox.axisSlab]
  · intro k hk
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
  · cases s <;> simp [placedGridBend, HalfOpenLatticeBox.axisSlab]
  · intro k hk
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk,
      placedGridRoom, placedGridCore, hAligned k hk]



def StackedPhysicalExit.bentTrackCells {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (q : Site 3) (j : Fin 3) :
    Finset (Site 3) :=
  E.outerLink.finsetCells ∪ (placedGridRoom T E.site).finsetCells ∪
    (placedGridBend T E.site q j (s j) false).finsetCells ∪ (placedGridRoom T q).finsetCells





end ContinuousRectangleTilings


