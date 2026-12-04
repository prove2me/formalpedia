-- Prove2me | Definitions.hex_6e.hex_7a.Def_RectangleTilingsMarkerColoring
-- name    : RectangleTilingsMarkerColoring
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:07:01.147616+00:00
-- url     : https://prove2.me/theorems/6e7a83a3-3a12-5702-9e93-bd46b7f64d5b
-- title:
--   RectangleTilingsMarkerColoring

import Mathlib.Topology.Piecewise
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
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Finite continuous coloring of marker graphs

The graph is given by finitely many lattice shifts on a clopen vertex set.
A clopen maximal independent set lowers the remaining degree by one, yielding
a continuous coloring with one more color than the specified degree bound.
The degree bound is explicit so that geometric packing bounds may be supplied
without replacing them by the generally larger number of available shifts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology







/-- Nonzero shifts in `F` that take a vertex to another vertex of `A`. -/
def markerNeighbors {d : ℕ} (F : Finset (Site d)) (A : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) : Finset (Site d) := by
  classical
  exact F.filter (fun g => g ≠ 0 ∧ shiftFree g x ∈ A)

@[simp] theorem mem_markerNeighbors {d : ℕ} (F : Finset (Site d))
    (A : Set (FreeBinaryShift d)) (x : FreeBinaryShift d) (g : Site d) :
    g ∈ markerNeighbors F A x ↔ g ∈ F ∧ g ≠ 0 ∧ shiftFree g x ∈ A := by
  classical
  simp [markerNeighbors]

def MarkerDegreeBound {d : ℕ} (F : Finset (Site d)) (A : Set (FreeBinaryShift d))
    (K : ℕ) : Prop := ∀ x ∈ A, (markerNeighbors F A x).card ≤ K





def ProperMarkerColoring {d : ℕ} {N : ℕ} (F : Finset (Site d))
    (A : Set (FreeBinaryShift d)) (c : FreeBinaryShift d → Fin N) : Prop :=
  ∀ g ∈ F, g ≠ 0 → ∀ x ∈ A, shiftFree g x ∈ A → c (shiftFree g x) ≠ c x





/-- Transport a color at the orbit origin to every lattice position. -/
def markerColorConfiguration {d N : ℕ} (c : FreeBinaryShift d → Fin N)
    (x : FreeBinaryShift d) : Site d → Fin N := fun u => c (shiftFree (-u) x)











end ContinuousRectangleTilings


