-- Prove2me | Theorems.hex_e9.hex_bd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pow_smul_mem
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.pow_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:43.118196+00:00
-- url     : https://prove2.me/theorems/e9bd5694-722d-5acc-86fc-76ad3892cb0c
-- title:
--   Xi Move P: pow smul mem
-- statement:
--   The Xi Move P construction uses the pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L698-L701
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L698-L701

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.pow_smul_mem {p : ℕ} {S : AddSubgroup V} {v : V} (hv : v ∈ S) (k : ℕ) : ((p : ℂ) ^ k) • v ∈ S := by sorry
