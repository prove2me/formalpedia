-- Prove2me | Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
-- name    : RectangleTilingsMacroFatness
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:47:16.514023+00:00
-- url     : https://prove2.me/theorems/c8fd8c5a-1e68-5f1d-bf16-1a30c085a59d
-- title:
--   RectangleTilingsMacroFatness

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
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Fat intersections of completed macrogrid carriers

The marking rule reads adjacent coarse-box sites within physical reach.
A completed cluster cannot have a marked edge leading to an outside cell.
For a cluster with at most two cells per axis, reach `3*M` suffices to
detect each coarse face strictly inside its physical carrier and near an
outer parallel endpoint. Here `M` bounds every macrogrid side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def macroCarrierBox {d : ℕ} (R : Box d) (phase : Offset R) (B : MacroIndexBlock d) :
    HalfOpenLatticeBox d :=
  ⟨periodicGridAnchor R phase B.lower,
    fun i => offsetVector phase i + (B.upper i + 1) * (R i : ℤ)⟩

def macroLowerBoundaryOrigin {d : ℕ} (B : MacroIndexBlock d) (i : Fin d) : Site d :=
  Function.update B.lower i (B.lower i - 1)

def macroUpperBoundaryOrigin {d : ℕ} (B : MacroIndexBlock d) (i : Fin d) : Site d :=
  Function.update B.lower i (B.upper i)











theorem macroCarrierBox_point_near_lower {d M : ℕ} (R : Box d) (phase : Offset R)
    {B : MacroIndexBlock d} (hwidth : B.WidthAtMost 1)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) {w : Site d}
    (hw : w ∈ (macroCarrierBox R phase B).cells) :
    CoordinateDistLE (2 * M) w (periodicGridAnchor R phase B.lower) := by
  intro i
  have hwi := hw i
  have hwidthi := hwidth i
  have hmesh' : (R i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmesh i
  have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
  change offsetVector phase i + B.lower i * (R i : ℤ) ≤ w i ∧
    w i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ) at hwi
  change |w i - (offsetVector phase i + B.lower i * (R i : ℤ))| ≤ ((2 * M : ℕ) : ℤ)
  rw [abs_of_nonneg (by omega), Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_right hwidthi hpos.le
  norm_num at hmul ⊢
  nlinarith





















end ContinuousRectangleTilings


