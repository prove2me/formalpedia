-- Prove2me | Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
-- name    : Formalism.MainNotions.Pk.EvD.of_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:43:12.964048+00:00
-- url     : https://prove2.me/theorems/f0a43088-dd44-4a5d-b72f-d150a364c5c1
-- title:
--   Ev D: of all
-- statement:
--   The Ev D construction uses the of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/DGamSmooth.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/DGamSmooth.lean#L21-L21

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions

theorem Formalism.MainNotions.Pk.EvD.of_all {eps : ℝ} (Fm : FamP eps) {P : D7 → Prop} (h : ∀ D, P D) : EvD Fm P := by sorry
