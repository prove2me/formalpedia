-- Prove2me | Theorems.hex_e7.hex_aa.Thm_Besicovitch_blueRootRedTrianglePacking_totalRadius
-- name    : Besicovitch.blueRootRedTrianglePacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:22.522841+00:00
-- url     : https://prove2.me/theorems/e7aa2b59-136c-5098-9b29-bded621ecf8b
-- title:
--   Besicovitch: blue Root Red Triangle Packing total Radius
-- statement:
--   The total radius of support `71` is one plus the red semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L518-L542
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L518-L542

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.blueRootRedTrianglePacking_totalRadius (configuration : SixPointConfiguration E)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootRedTrianglePacking configuration hredLeft hredRight).totalRadius =
      1 + (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
        dist (configuration .red .left) (configuration .red .right)) / 2 := by sorry
