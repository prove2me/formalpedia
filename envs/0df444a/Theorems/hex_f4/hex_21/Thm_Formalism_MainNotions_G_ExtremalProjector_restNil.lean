-- Prove2me | Theorems.hex_f4.hex_21.Thm_Formalism_MainNotions_G_ExtremalProjector_restNil
-- name    : Formalism.MainNotions.G.ExtremalProjector.restNil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:06:03.12185+00:00
-- url     : https://prove2.me/theorems/f421f1c7-1410-48b5-aaf2-eb2b3d1d5c22
-- title:
--   Extremal Projector: rest Nil
-- statement:
--   The Extremal Projector construction uses the rest Nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/PfTrunc.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/PfTrunc.lean#L11-L42

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ExtremalProjector.restNil : RestNil := by sorry
