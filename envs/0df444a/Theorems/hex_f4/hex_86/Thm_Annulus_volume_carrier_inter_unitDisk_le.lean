-- Prove2me | Theorems.hex_f4.hex_86.Thm_Annulus_volume_carrier_inter_unitDisk_le
-- name    : Annulus.volume_carrier_inter_unitDisk_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:42.975334+00:00
-- url     : https://prove2.me/theorems/f486edc0-844a-5327-bd4c-0cf428102775
-- title:
--   Annulus: volume carrier inter unit Disk le
-- statement:
--   A plank meets the unit disk in area at most `2 w(P)`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L26-L30
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L26-L30

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.volume_carrier_inter_unitDisk_le (P : Plank) :
    volume (P.carrier ∩ unitDisk) ≤ ENNReal.ofReal (2 * P.width) := by sorry
