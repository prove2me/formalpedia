-- Prove2me | Definitions.hex_c7.hex_b7.Def_RectangleTilingsPadding
-- name    : RectangleTilingsPadding
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:00.359465+00:00
-- url     : https://prove2.me/theorems/c7b7a7cd-2ee1-5a34-b56f-c9a7764722f9
-- title:
--   RectangleTilingsPadding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Definitions.hex_ec.hex_ef.Def_RectangleTilingsLayer
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

@[simp] theorem padBox_castAdd {r k : ℕ} (R : Box r) (i : Fin r) :
    padBox (k := k) R (i.castAdd k) = R i :=
  Fin.append_left _ _ _

@[simp] theorem padBox_natAdd {r k : ℕ} (R : Box r) (i : Fin k) :
    padBox (k := k) R (i.natAdd r) = 1 :=
  Fin.append_right _ _ _

 theorem mem_padPalette_of_mem {r : ℕ} {P : Finset (Box r)}
    {R : Box r} (hR : R ∈ P) (k : ℕ) :
    padBox (k := k) R ∈ padPalette P k :=
  Finset.mem_map_of_mem _ hR

@[simp] theorem padPalette_nonempty {r k : ℕ} {P : Finset (Box r)} :
    (padPalette P k).Nonempty ↔ P.Nonempty :=
  Finset.map_nonempty

@[simp] theorem volume_padBox {r k : ℕ} (R : Box r) :
    volume (padBox (k := k) R) = volume R := by
  unfold volume
  rw [Fin.prod_univ_add]
  simp

@[simp] theorem volumeGCDOne_padPalette {r k : ℕ} {P : Finset (Box r)} :
    VolumeGCDOne (padPalette P k) ↔ VolumeGCDOne P := by
  have h : (padPalette P k).gcd volume = P.gcd volume := by
    apply Nat.dvd_antisymm
    · apply Finset.dvd_gcd
      intro R hR
      simpa using Finset.gcd_dvd (f := volume) (mem_padPalette_of_mem hR k)
    · apply Finset.dvd_gcd
      intro R hR
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hR
      change P.gcd volume ∣ volume (padBox (k := k) A)
      simpa using Finset.gcd_dvd (f := volume) hA
  simp [VolumeGCDOne, h]





end ContinuousRectangleTilings


