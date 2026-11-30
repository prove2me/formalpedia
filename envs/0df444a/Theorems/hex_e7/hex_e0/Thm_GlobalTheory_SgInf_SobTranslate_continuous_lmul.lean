-- Prove2me | Theorems.hex_e7.hex_e0.Thm_GlobalTheory_SgInf_SobTranslate_continuous_lmul
-- name    : GlobalTheory.SgInf.SobTranslate.continuous_lmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:56.743906+00:00
-- url     : https://prove2.me/theorems/e7e00709-c841-54eb-8c90-ffc54374f263
-- title:
--   Sob Translate: continuous lmul
-- statement:
--   The Sob Translate construction uses the continuous lmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevIneqTranslateCompact.lean#L64-L67

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.SobTranslate
variable {k r : ℕ}

theorem GlobalTheory.SgInf.SobTranslate.continuous_lmul (a : Mat k r) : Continuous (lmulM a : Mt k r → Mt k r) := by sorry
