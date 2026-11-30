-- Prove2me | Theorems.hex_ed.hex_23.Thm_RootFieldNumerics_M5_Maj_neg
-- name    : RootFieldNumerics.M5.Maj.neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:25:41.797393+00:00
-- url     : https://prove2.me/theorems/ed23f04d-3489-5ad9-a3da-baeaa29f4d7d
-- title:
--   Maj: neg
-- statement:
--   The Maj construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L39-L42

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5

theorem RootFieldNumerics.M5.Maj.neg {f : Polynomial ℝ} {c A : ℝ} (hf : Maj f c A) : Maj (-f) c A := by sorry
