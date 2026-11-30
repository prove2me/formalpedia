-- Prove2me | Theorems.hex_e6.hex_c5.Thm_GlobalTheory_AlmostEt_approxRoot_exists_val_pow
-- name    : GlobalTheory.AlmostEt.approxRoot_exists_val_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:15.49613+00:00
-- url     : https://prove2.me/theorems/e6c57547-eed5-4705-87a7-3e04f06bc007
-- title:
--   Almost Et: approx Root exists val pow
-- statement:
--   The Almost Et construction uses the approx Root exists val pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShell.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShell.lean#L9-L20

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L]

theorem GlobalTheory.AlmostEt.approxRoot_exists_val_pow {p : ℕ} {v : Valuation L ℝ≥0} {F : Subfield L}
    (hA : ApproxRoot p v F) {u : L} (hu : u ∈ F) (hu0 : u ≠ 0) :
    ∃ w ∈ F, v w ^ p = v u := by sorry
