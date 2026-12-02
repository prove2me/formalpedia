-- Prove2me | Theorems.hex_ea.hex_ed.Thm_Besicovitch_redRootEdgeBlueTrianglePacking_virtualDiameter
-- name    : Besicovitch.redRootEdgeBlueTrianglePacking_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:27.339283+00:00
-- url     : https://prove2.me/theorems/eaed15e1-5541-50a0-abcd-e6f9bf8988fb
-- title:
--   Besicovitch: red Root Edge Blue Triangle Packing virtual Diameter
-- statement:
--   The virtual diameter of supports `37` and `57` is the root-edge split diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L311-L468
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L311-L468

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

theorem Besicovitch.redRootEdgeBlueTrianglePacking_virtualDiameter
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R M x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hR_one : R ≤ 1) (hM : 1 ≤ M) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).virtualDiameter =
      rootEdgeSplitDiameter R M x (redRootBlueTriangleReach configuration)
        (redChildBlueTriangleReach configuration redLabel) := by sorry
