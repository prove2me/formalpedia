-- Prove2me | Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
-- name    : RectangleTilingsLatticeMarkers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:50.980718+00:00
-- url     : https://prove2.me/theorems/9636ba96-f263-5f2a-98e6-7222136aba4f
-- title:
--   RectangleTilingsLatticeMarkers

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
import Definitions.hex_ae.hex_33.Def_RectangleTilingsMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Separated and syndetic lattice markers

Specialization of clopen markers to the integer coordinate cube. Coordinate
distance is the sup-distance convention: every coordinate difference is at
most the displayed radius. The marker configuration uses `shiftFree (-u)` at
site `u`, matching the manuscript's action `x(u - g)`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology

def latticeCube (d R : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))

@[simp] theorem mem_latticeCube {d R : ℕ} (g : Site d) :
    g ∈ latticeCube d R ↔ ∀ i, |g i| ≤ (R : ℤ) := by
  simp only [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem zero_mem_latticeCube (d R : ℕ) : (0 : Site d) ∈ latticeCube d R := by
  simp only [mem_latticeCube, Pi.zero_apply, abs_zero]
  exact fun _ => Nat.cast_nonneg R



def CoordinateDistLE {d : ℕ} (R : ℕ) (a b : Site d) : Prop :=
  ∀ i, |a i - b i| ≤ (R : ℤ)

theorem coordinateDistLE_iff_sub_mem_cube {d R : ℕ} (a b : Site d) :
    CoordinateDistLE R a b ↔ a - b ∈ latticeCube d R := by
  simp only [CoordinateDistLE, mem_latticeCube, Pi.sub_apply]

def LatticeSeparated {d : ℕ} (R : ℕ) (S : Set (Site d)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ CoordinateDistLE R a b

def LatticeSyndetic {d : ℕ} (R : ℕ) (S : Set (Site d)) : Prop :=
  ∀ a : Site d, ∃ b ∈ S, CoordinateDistLE R b a



/-- Marker sites in the coordinate system based at a free configuration. -/
def markerPositions {d : ℕ} (M : Set (FreeBinaryShift d)) (x : FreeBinaryShift d) :
    Set (Site d) := {u | shiftFree (-u) x ∈ M}







def markerConfiguration {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) : Site d → Bool :=
  fun u => M.boolIndicator (shiftFree (-u) x)

@[simp] theorem markerConfiguration_eq_true {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) (u : Site d) :
    markerConfiguration M x u = true ↔ u ∈ markerPositions M x :=
  (M.mem_iff_boolIndicator (shiftFree (-u) x)).symm









end ContinuousRectangleTilings


