-- Prove2me | Theorems.hex_f8.hex_57.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ex_int
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ex_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:51.584611+00:00
-- url     : https://prove2.me/theorems/f857da22-7970-5895-8558-f6721a0e934f
-- title:
--   Xi Move P: Ex int
-- statement:
--   The Xi Move P construction uses the Ex int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1046-L1050
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1046-L1050

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ex_int (k : ℤ) : Ex (k : ℝ) = 1 := by sorry
