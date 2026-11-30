-- Prove2me | Theorems.hex_df.hex_6c.Thm_Formalism_FourierDecayAlt_TL_qq_Dr
-- name    : Formalism.FourierDecayAlt.TL.qq_Dr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:15.284419+00:00
-- url     : https://prove2.me/theorems/df6c8548-b309-521a-b2e5-e46fbb4be40e
-- title:
--   TL: qq Dr
-- statement:
--   The TL construction uses the qq Dr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteAvrBvrOfCommuteSiteOps.lean#L135-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteAvrBvrOfCommuteSiteOps.lean#L135-L143

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}

theorem Formalism.FourierDecayAlt.TL.qq_Dr {L : LevelData A r} {st : Start A} (h : AHyp L st) (Y : ℂ) (i j : Fin 2) :
    cDr L (st.QQ Y i j) = st.QQ Y i j ∧ cDrb L (st.QQ Y i j) = st.QQ Y i j := by sorry
