-- Prove2me | Theorems.hex_e0.hex_87.Thm_GlobalTheory_LeviCut_adjBdd_holds
-- name    : GlobalTheory.LeviCut.adjBdd_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:37.146025+00:00
-- url     : https://prove2.me/theorems/e087e2f6-7a35-5b8f-b839-b64842fd8779
-- title:
--   Levi Cut: adj Bdd holds
-- statement:
--   The Levi Cut construction uses the adj Bdd holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointActionEndomorphismWeightBound.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointActionEndomorphismWeightBound.lean#L24-L51

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_35.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionEndomorphismWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.adjBdd_holds : AdjBdd := by sorry
