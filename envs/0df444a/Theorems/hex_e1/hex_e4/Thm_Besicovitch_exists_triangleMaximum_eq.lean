-- Prove2me | Theorems.hex_e1.hex_e4.Thm_Besicovitch_exists_triangleMaximum_eq
-- name    : Besicovitch.exists_triangleMaximum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:06.196082+00:00
-- url     : https://prove2.me/theorems/e1e42ed4-6f44-5e02-acec-809a8b45597a
-- title:
--   Besicovitch: exists triangle Maximum eq
-- statement:
--   A triangle maximum is attained at one of its three labels.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L281-L287
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L281-L287

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.exists_triangleMaximum_eq (value : SixPointLabel → ℝ) :
    ∃ label, triangleMaximum value = value label := by sorry
