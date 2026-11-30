-- Prove2me | Theorems.hex_ef.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_sub_val
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_sub_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:26.33172+00:00
-- url     : https://prove2.me/theorems/ef977156-f3f8-5e8d-bad0-55f003110dcb
-- title:
--   Pf: ea e S sub val
-- statement:
--   The Pf construction uses the ea e S sub val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L24-L30

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_sub_val (s s' : Fin n') : (ea_eS hn s' - ea_eS hn s).val = (s'.val + n' - s.val) % n' := by sorry
