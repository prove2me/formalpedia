-- Prove2me | Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
-- name    : RectangleTilingsExactRegionStretch
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:58.179365+00:00
-- url     : https://prove2.me/theorems/32ec894e-10ba-5e3c-9df9-fc3c0d116c92
-- title:
--   RectangleTilingsExactRegionStretch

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Stretch a finite tiled region together with every literal omitted box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ}

 def stretchedUnit (φ : Fin d → ℤ → ℤ) (u : Site d) : HalfOpenLatticeBox d :=
  stretchedLatticeBox φ ⟨u, fun j => u j + 1⟩

def stretchFiniteRegion (φ : Fin d → ℤ → ℤ) (U : Finset (Site d)) : Finset (Site d) :=
  U.biUnion fun u => (stretchedUnit φ u).finsetCells



















end ContinuousRectangleTilings


