-- Prove2me | Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
-- name    : RectangleTilingsRodPrivateColumns
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:50.9759+00:00
-- url     : https://prove2.me/theorems/9fb5825d-b41b-5bd5-bb7a-f4f0e9ecb7fe
-- title:
--   RectangleTilingsRodPrivateColumns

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
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Actual private columns avoiding arbitrarily long rods

The target normal coordinate is zero. A rod of normal direction one is
excluded only in coordinate two, and conversely. A zero-normal rod is
excluded in both bounded transverse coordinates. Terminal-room projections
are excluded in both coordinates as needed by the literal local escapes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.RodPrivateColumns

open SparseDetours PrivateColumnPlacement

def transverse (R : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 2 :=
  ⟨fun j => R.lower j.succ, fun j => R.upper j.succ⟩

def forbidden {κ ι : Type} [DecidableEq ι] (I : Finset κ) (J : Finset ι)
    (normal : ι → Fin 3) (j : Fin 2) : Finset (κ ⊕ ι) :=
  I.disjSum (J.filter (fun r => normal r ≠ j.succ))

def obstacle {κ ι : Type} (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3) :
    κ ⊕ ι → HalfOpenLatticeBox 2 := Sum.elim T (fun r => transverse (R r))





end ContinuousRectangleTilings.RodPrivateColumns


