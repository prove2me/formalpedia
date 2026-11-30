-- Prove2me | Theorems.hex_e7.hex_52.Thm_Formalism_InvariantFactorPaths_L4_raising_keeps_last_letter
-- name    : Formalism.InvariantFactorPaths.L4.raising_keeps_last_letter
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:37:01.225942+00:00
-- url     : https://prove2.me/theorems/e752cd24-b7e6-4dad-b7a3-641fefb49380
-- title:
--   L4: raising keeps last letter
-- statement:
--   The L4 construction uses the raising keeps last letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/RaisingKeepsEarlyLetters.lean#L192-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/RaisingKeepsEarlyLetters.lean#L192-L277

import Definitions.hex_c7.hex_3c.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementD
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_3d.hex_85.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FiltrationBotHolds
import Definitions.hex_04.hex_7d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RaisingKeepsEarlyLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.L4.raising_keeps_last_letter : UKeepsLast := by sorry
