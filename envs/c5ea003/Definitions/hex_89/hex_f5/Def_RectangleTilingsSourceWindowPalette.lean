-- Prove2me | Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
-- name    : RectangleTilingsSourceWindowPalette
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:17:46.966626+00:00
-- url     : https://prove2.me/theorems/89f5edbd-3290-5c31-8eeb-74c71f65edf8
-- title:
--   RectangleTilingsSourceWindowPalette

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
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Three protected source windows

Fat disjoint primitives permit at most one close neighbor on either side
of their normal interval once their protected transverse points are close.
A finite greedy choice then needs only three candidate windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}

/-- Endpoint clearance of the two half-open intervals on coordinate `i`. -/
def sourceIntervalClear (G : ℤ) (A B : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  A.upper i + G ≤ B.lower i ∨ B.upper i + G ≤ A.lower i

/-- Separation of the bounding boxes in at least one coordinate. -/
def sourceWindowsClear (G : ℤ) (A B : HalfOpenLatticeBox d) : Prop :=
  ∃ i, sourceIntervalClear G A B i



/-- The potential conflict relation between same-normal primitives. -/
def sourceWindowNear (G R : ℤ) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d)
    (baseline : ι → Site d) (p q : ι) : Prop :=
  normal p = normal q ∧ ¬ sourceIntervalClear G (B p) (B q) (normal p) ∧
    ∀ k ≠ normal p, |baseline p k - baseline q k| ≤ R

instance (G R : ℤ) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d)
    (baseline : ι → Site d) : DecidableRel (sourceWindowNear G R B normal baseline) := by
  intro p q
  unfold sourceWindowNear sourceIntervalClear
  infer_instance











/-- The window stays inside the primitive, with a protected margin along
each transverse coordinate. -/
def sourceWindowProtected (G : ℤ) (i : Fin d) (B W : HalfOpenLatticeBox d) : Prop :=
  ∀ k, B.lower k + (if k = i then 0 else G) ≤ W.lower k ∧
    W.upper k + (if k = i then 0 else G) ≤ B.upper k

















end ContinuousRectangleTilings


