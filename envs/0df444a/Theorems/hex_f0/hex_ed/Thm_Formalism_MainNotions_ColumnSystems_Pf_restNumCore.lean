-- Prove2me | Theorems.hex_f0.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_restNumCore
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restNumCore
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:38.199334+00:00
-- url     : https://prove2.me/theorems/f0ed1cd9-5de0-5dac-99ed-802d5ada9fba
-- title:
--   Pf: rest Num Core
-- statement:
--   The Pf construction uses the rest Num Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCXNum.lean#L285-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCXNum.lean#L285-L286

import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_00.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCXNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.restNumCore : RestNumCore := by sorry
