-- Prove2me | Theorems.hex_ee.hex_ab.Thm_Formalism_L2_FormalSeriesBounds_OAct_uncurry_sub
-- name    : Formalism.L2.FormalSeriesBounds.OAct.uncurry_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:46:15.71887+00:00
-- url     : https://prove2.me/theorems/eeab3dc7-598a-4e2b-af49-43329f32359d
-- title:
--   OAct: uncurry sub
-- statement:
--   The OAct construction uses the uncurry sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L23-L26

import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OAct
open PartialDerivEval LogEx OActLog OActSg
variable {C : Type} [Field C]
variable {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.OAct.uncurry_sub (f g : PS C 1 dd) : un1 (f - g) = un1 f - un1 g := by sorry
