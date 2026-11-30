-- Prove2me | Theorems.hex_e0.hex_14.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpLinearMap_injective
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:08:31.779719+00:00
-- url     : https://prove2.me/theorems/e014a645-586f-41c3-8a08-0a8807b48aef
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Linear Map injective
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the signed Lp Linear Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L17-L28
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryEquivariance.lean#L17-L28

import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpLinearMap_injective {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Injective (signedLpLinearMap Q Qdual hsym) := by sorry
