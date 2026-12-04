-- Prove2me | Definitions.hex_ae.hex_33.Def_RectangleTilingsMarkers
-- name    : RectangleTilingsMarkers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:37.869194+00:00
-- url     : https://prove2.me/theorems/ae33902a-6fcd-5fe1-a4fd-7c8298eeca18
-- title:
--   RectangleTilingsMarkers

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
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Clopen markers for finite sets of lattice shifts

Local finite-coordinate separation gives a countable clopen independent cover.
A greedy construction then gives a clopen independent set whose finite shift
saturation covers the whole free binary shift.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set Topology TopologicalSpace

instance markerFreeBinaryShiftSecondCountable (d : ℕ) :
    SecondCountableTopology (FreeBinaryShift d) := by
  unfold FreeBinaryShift
  exact Subtype.secondCountableTopology _

@[simp] theorem marker_shiftFree_zero {d : ℕ} (x : FreeBinaryShift d) :
    shiftFree 0 x = x := by
  apply Subtype.ext
  funext u
  simp [shiftFree, shift]

theorem marker_shiftFree_add {d : ℕ} (g h : Site d) (x : FreeBinaryShift d) :
    shiftFree g (shiftFree h x) = shiftFree (g + h) x := by
  apply Subtype.ext
  funext u
  change x.val ((u - g) - h) = x.val (u - (g + h))
  simp only [sub_sub]

@[simp] theorem marker_shiftFree_neg_cancel {d : ℕ} (g : Site d) (x : FreeBinaryShift d) :
    shiftFree (-g) (shiftFree g x) = x := by
  rw [marker_shiftFree_add]
  simp



def ShiftIndependent {d : ℕ} (F : Finset (Site d)) (S : Set (FreeBinaryShift d)) : Prop :=
  ∀ g ∈ F, g ≠ 0 → ∀ x ∈ S, shiftFree g x ∉ S





/-- Points whose one-step `F` neighborhood meets a set. -/
def markerSaturation {d : ℕ} (F : Finset (Site d)) (S : Set (FreeBinaryShift d)) :
    Set (FreeBinaryShift d) := ⋃ g ∈ F, shiftFree g ⁻¹' S



/-- At stage `n`, add the still-unblocked part of the `n`th clopen cover set. -/
def markerStage {d : ℕ} (F : Finset (Site d)) (C : ℕ → Set (FreeBinaryShift d)) :
    ℕ → Set (FreeBinaryShift d)
  | 0 => ∅
  | n + 1 => markerStage F C n ∪ (C n \ markerSaturation F (markerStage F C n))







def markerSet {d : ℕ} (F : Finset (Site d)) (C : ℕ → Set (FreeBinaryShift d)) :
    Set (FreeBinaryShift d) := ⋃ n, markerStage F C n











end ContinuousRectangleTilings


