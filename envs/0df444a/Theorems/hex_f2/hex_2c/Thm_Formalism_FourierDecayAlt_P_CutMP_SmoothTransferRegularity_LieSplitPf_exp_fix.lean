-- Prove2me | Theorems.hex_f2.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_exp_fix
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.exp_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:30:40.50647+00:00
-- url     : https://prove2.me/theorems/f22c934b-25bd-5993-90df-d6456350a4ec
-- title:
--   Lie Split Pf: exp fix
-- statement:
--   The Lie Split Pf construction uses the exp fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L40-L63

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_d7.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx2_exp_fix
import Theorems.hex_96.hex_9b.Thm_Formalism_FourierDecayAlt_P_Qx3_exp_fix
import Theorems.hex_24.hex_0d.Thm_Formalism_FourierDecayAlt_Q_EabLie_exp_fix
import Theorems.hex_9c.hex_03.Thm_Formalism_FourierDecayAlt_Q_TInvW_exp_fix
import Theorems.hex_ea.hex_66.Thm_Formalism_FourierDecayAlt_Q_TPresLie_exp_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.exp_fix (A : PI.Mx k r) (v : Fin (2 * r + k + 1) → ℂ) (hv : A *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) *ᵥ v = v := by sorry
