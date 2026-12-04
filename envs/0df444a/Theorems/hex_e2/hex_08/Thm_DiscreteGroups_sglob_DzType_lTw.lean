-- Prove2me | Theorems.hex_e2.hex_08.Thm_DiscreteGroups_sglob_DzType_lTw
-- name    : DiscreteGroups.sglob.DzType.lTw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:15:41.154161+00:00
-- url     : https://prove2.me/theorems/e2089d6b-3078-5f42-bab8-24f131bc9eb6
-- title:
--   Dz Type: l Tw
-- statement:
--   The Dz Type construction uses the l Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LTw.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LTw.lean#L14-L39

import Mathlib
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
import Definitions.hex_7e.hex_d1.Def_Development_DiscreteGroups_GlobalIrreducibility_LTw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.LocLanglands
  GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.lTw : LTw := by sorry
