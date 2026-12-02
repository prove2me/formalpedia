-- Prove2me | Theorems.hex_e3.hex_ec.Thm_Besicovitch_blueRootEdgeRedTrianglePacking_totalRadius
-- name    : Besicovitch.blueRootEdgeRedTrianglePacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:21.386157+00:00
-- url     : https://prove2.me/theorems/e3ec254f-00fe-558a-bfed-26f8c5d8e137
-- title:
--   Besicovitch: blue Root Edge Red Triangle Packing total Radius
-- statement:
--   The total radius of a blue root-edge packing is its edge length plus a semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L529-L562
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L529-L562

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.blueRootEdgeRedTrianglePacking_totalRadius
    (configuration : SixPointConfiguration E) (blueLabel : SixPointLabel)
    (hblueLabel : blueLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .blue .root) (configuration .blue blueLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist hR_one hx_zero hx_R
      hredLeft hredRight).totalRadius = R +
      (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
          dist (configuration .red .left) (configuration .red .right)) / 2 := by sorry
