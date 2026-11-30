-- Prove2me | Theorems.hex_ea.hex_a5.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_cGE_nonneg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.cGE_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:46:09.435777+00:00
-- url     : https://prove2.me/theorems/eaa53999-0cae-532c-806d-7b3379800bed
-- title:
--   St: c GE nonneg
-- statement:
--   The St construction uses the c GE nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/StarNum.lean#L42-L48

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St

theorem Formalism.MainNotions.AuxBlock8.Pf.St.cGE_nonneg (eps : ℝ) (he : 0 < eps) : 0 ≤ cGE eps := by sorry
