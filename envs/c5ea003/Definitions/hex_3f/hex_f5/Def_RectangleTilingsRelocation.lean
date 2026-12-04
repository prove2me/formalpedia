-- Prove2me | Definitions.hex_3f.hex_f5.Def_RectangleTilingsRelocation
-- name    : RectangleTilingsRelocation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:33:22.796599+00:00
-- url     : https://prove2.me/theorems/3ff5fecc-b52d-5872-b68d-d57fb873d3f2
-- title:
--   RectangleTilingsRelocation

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
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Literal intervals for relocation corrections

A normal displacement of a box transfers two literal intervals at its
ends. The identity remains exact after intersection with each coarse region.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators





/-- A translation along one axis changes precisely that axis interval. -/
theorem HalfOpenLatticeBox.translate_axisSlab_single {d : ℕ}
    (B : HalfOpenLatticeBox d) (i : Fin d) (a b delta : ℤ) :
    (B.axisSlab i a b).translate (Pi.single i delta) =
      B.axisSlab i (a + delta) (b + delta) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.translate, add_comm]
    | simp [HalfOpenLatticeBox.axisSlab, HalfOpenLatticeBox.translate, hj]



end ContinuousRectangleTilings


