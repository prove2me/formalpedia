-- Prove2me | Theorems.hex_fb.hex_4b.Thm_Besicovitch_row_obstruction_excludes_root_triangle_endpoint
-- name    : Besicovitch.row_obstruction_excludes_root_triangle_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:24.424604+00:00
-- url     : https://prove2.me/theorems/fb4b5601-a170-567d-890b-7be82588a41b
-- title:
--   Besicovitch: row obstruction excludes root triangle endpoint
-- statement:
--   A four-child row obstruction is incompatible with the corresponding root-triangle endpoint.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L379-L390
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RowColumnRescue.lean#L379-L390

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

theorem Besicovitch.row_obstruction_excludes_root_triangle_endpoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p w₁ w₂ : E) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
    (hseparation : barC ≤ ‖w₁ - w₂‖)
    (hrow : 4 * barC ^ 2 - 3 * barC + 2 ≤
      ‖e - p - w₁‖ + ‖e - p - w₂‖) :
    ‖e - w₁‖ < barC - 1 +
      ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2 := by sorry
