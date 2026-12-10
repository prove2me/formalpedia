-- Prove2me | Theorems.hex_fa.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_eqv_apply
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.eqv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:41:40.210631+00:00
-- url     : https://prove2.me/theorems/fa4aa634-315a-560c-9e9b-d82d6ca350cb
-- title:
--   Col Val S: eqv apply
-- statement:
--   The Col Val S construction uses the eqv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NatInvMemIntW.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NatInvMemIntW.lean#L20-L20

import Definitions.hex_ea.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfFin
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.eqv_apply (y : (D.sp.X 0).V) : eqv D y = crd y := by sorry
