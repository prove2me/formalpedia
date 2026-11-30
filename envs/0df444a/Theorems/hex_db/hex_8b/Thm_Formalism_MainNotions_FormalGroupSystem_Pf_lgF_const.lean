-- Prove2me | Theorems.hex_db.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lgF_const
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lgF_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:10.903961+00:00
-- url     : https://prove2.me/theorems/db8b63fb-70e2-58c5-bf89-f30e90545c76
-- title:
--   Pf: lg F const
-- statement:
--   The Pf construction uses the lg F const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/InParamMap.lean#L17-L19

import Definitions.hex_0e.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntRPsubst
import Definitions.hex_09.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InParamMap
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lgF_const : PowerSeries.constantCoeff (lgF K' p) = 0 := by sorry
