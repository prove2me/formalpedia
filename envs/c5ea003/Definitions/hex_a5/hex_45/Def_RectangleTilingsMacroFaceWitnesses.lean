-- Prove2me | Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
-- name    : RectangleTilingsMacroFaceWitnesses
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:38:36.623815+00:00
-- url     : https://prove2.me/theorems/a54555f4-8466-575f-8fbe-501bd520cf6d
-- title:
--   RectangleTilingsMacroFaceWitnesses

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Physical coarse-face witnesses for macrogrid merging

A marked grid edge has a lattice site in its assigned coarse box adjacent
to the chosen parallel face. Its physical distance to the lower macrocell
anchor and the normal distance of the face level to the grid plane are
bounded separately. These explicit bounds let the regulated coarse-box
level theorem imply `MarkedPlaneExclusion`.

The remaining geometric choice is the physical reach: a tangential
marking rule must supply a witness satisfying the displayed full-distance
bound. No fragment-fatness assertion is made here.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def coarseFaceLevel {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) : ℤ :=
  if upper then (boxes w).upper i else (boxes w).lower i

/-- An integer cell of the assigned coarse box abutting the chosen face. -/
def CoarseFaceAdjacent {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) : Prop :=
  w ∈ (boxes w).cells ∧
    if upper then w i + 1 = (boxes w).upper i else w i = (boxes w).lower i



/-- A witness to a marked edge between cells indexed by `u` and `u+e_i`.
`reach` is a full coordinate-distance bound in physical lattice units. -/
def MacroGridFaceMarked {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (u : Site d) (i : Fin d) : Prop :=
  ∃ (w : Site d) (upper : Bool), CoarseFaceAdjacent boxes w i upper ∧
    CoordinateDistLE reach w (periodicGridAnchor R phase u) ∧
    |coarseFaceLevel boxes w i upper -
      (offsetVector phase i + (u i + 1) * (R i : ℤ))| ≤ (margin : ℤ)

theorem periodicGridAnchor_distance {d N M : ℕ} (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) {u v : Site d} (huv : CoordinateDistLE N u v) :
    CoordinateDistLE (N * M) (periodicGridAnchor R phase u) (periodicGridAnchor R phase v) := by
  intro i
  change |offsetVector phase i + u i * (R i : ℤ) -
    (offsetVector phase i + v i * (R i : ℤ))| ≤ ((N * M : ℕ) : ℤ)
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (R i : ℤ) from Nat.cast_nonneg _), Nat.cast_mul]
  have hmesh' : (R i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmesh i
  exact (mul_le_mul_of_nonneg_right (huv i) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hmesh' (Nat.cast_nonneg _))









end ContinuousRectangleTilings


