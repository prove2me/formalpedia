-- Prove2me | Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:34:21.951606+00:00
-- url     : https://prove2.me/theorems/ff2e6981-c58a-5fbf-897b-e46ba34920b0
-- title:
--   Bd: mono
-- statement:
--   The Bd construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L287-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L287-L288

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono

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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.mono {a : D.host.K} {e1 e2 f1 f2 : ℤ} (h : Bd D lam a e1 e2) (h1 : e1 ≤ f1) (h2 : e2 ≤ f2) :
    Bd D lam a f1 f2 := by sorry
