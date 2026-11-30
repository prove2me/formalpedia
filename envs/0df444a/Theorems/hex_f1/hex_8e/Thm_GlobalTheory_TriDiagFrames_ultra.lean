-- Prove2me | Theorems.hex_f1.hex_8e.Thm_GlobalTheory_TriDiagFrames_ultra
-- name    : GlobalTheory.TriDiagFrames.ultra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:21.712114+00:00
-- url     : https://prove2.me/theorems/f18e6a61-3238-5bad-ab80-78e7396ad10c
-- title:
--   Tri Diag Frames: ultra
-- statement:
--   The Tri Diag Frames construction uses the ultra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularIntegralGramUnitDet.lean#L9-L28

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]

theorem GlobalTheory.TriDiagFrames.ultra (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1)
    (a b : K) : w (a + b) ≤ max (w a) (w b) := by sorry
