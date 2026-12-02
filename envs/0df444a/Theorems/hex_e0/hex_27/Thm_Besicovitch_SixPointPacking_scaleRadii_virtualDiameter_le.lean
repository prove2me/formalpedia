-- Prove2me | Theorems.hex_e0.hex_27.Thm_Besicovitch_SixPointPacking_scaleRadii_virtualDiameter_le
-- name    : Besicovitch.SixPointPacking.scaleRadii_virtualDiameter_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:07.845397+00:00
-- url     : https://prove2.me/theorems/e0270dec-9b74-5b61-ba1e-db29c4dcd455
-- title:
--   Six Point Packing: scale Radii virtual Diameter le
-- statement:
--   Shrinking radii cannot increase the virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L62-L79
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L62-L79

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.scaleRadii_virtualDiameter_le (packing : SixPointPacking configuration) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (packing.scaleRadii q hq0 hq1).virtualDiameter ≤ packing.virtualDiameter := by sorry
