-- Prove2me | Theorems.hex_f1.hex_8b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_mem_horizonCoordinates_iff
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.mem_horizonCoordinates_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:16:26.776359+00:00
-- url     : https://prove2.me/theorems/f18bc176-ea0c-503f-9ce1-699825f7f6f8
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: mem horizon Coordinates iff
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the mem horizon Coordinates iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L16-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L16-L26

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerS5A2Envelope.mem_horizonCoordinates_iff {d T : ℕ} (hTd : T ≤ d) (j : Fin d) :
    j ∈ horizonCoordinates d T hTd ↔ j.val < T := by sorry
