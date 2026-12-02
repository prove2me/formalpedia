-- Prove2me | Theorems.hex_f9.hex_d2.Thm_Besicovitch_rootEdge_failure_routing
-- name    : Besicovitch.rootEdge_failure_routing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:16.401219+00:00
-- url     : https://prove2.me/theorems/f9d2e1ba-3e35-53a6-be6f-a25a230addec
-- title:
--   Besicovitch: root Edge failure routing
-- statement:
--   Failure of every root-edge split selects one of its sixteen routing terms.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L89-L102
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L89-L102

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

theorem Besicovitch.rootEdge_failure_routing {R M T : ℝ}
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 ≤ R)
    (hfail : ∀ x : ℝ, 0 ≤ x → x ≤ R →
      T < rootEdgeSplitDiameter R M x rootReach childReach) :
    T < 2 * M ∨ (∃ label, T < rootReach label) ∨
      (∃ label, T < childReach label) ∨
      ∃ rootLabel childLabel,
        2 * T < R + rootReach rootLabel + childReach childLabel := by sorry
