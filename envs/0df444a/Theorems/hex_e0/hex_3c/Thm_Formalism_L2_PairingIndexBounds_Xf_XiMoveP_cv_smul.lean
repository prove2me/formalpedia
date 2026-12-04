-- Prove2me | Theorems.hex_e0.hex_3c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_smul
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cv_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:22.274616+00:00
-- url     : https://prove2.me/theorems/e03c6d62-4932-5a9c-bc70-4924e212556b
-- title:
--   Xi Move P: cv smul
-- statement:
--   The Xi Move P construction uses the cv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L341-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L341-L343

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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cv_smul {r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (a : D.host.K) (ξ : Fin r → D.host.K) :
    cv D cc δ b (fun i => a * ξ i) = fK D a • cv D cc δ b ξ := by sorry
