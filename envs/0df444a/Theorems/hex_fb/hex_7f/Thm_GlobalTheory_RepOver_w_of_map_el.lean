-- Prove2me | Theorems.hex_fb.hex_7f.Thm_GlobalTheory_RepOver_w_of_map_el
-- name    : GlobalTheory.RepOver.w_of_map_el
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:53:29.966577+00:00
-- url     : https://prove2.me/theorems/fb7fe82f-2e8b-5cba-9081-3ace401d9581
-- title:
--   Rep Over: w of map el
-- statement:
--   The Rep Over construction uses the w of map el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L68-L70

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.RepOver
variable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 1)

theorem GlobalTheory.RepOver.w_of_map_el {Y V : Over S} {a : Y.left ⟶ V.left} {v : F.obj (op V)} {y : F.obj (op Y)}
    (h : (tot F).map a.op (el F v) = el F y) : a ≫ V.hom = Y.hom := by sorry
