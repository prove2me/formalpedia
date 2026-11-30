-- Prove2me | Theorems.hex_e1.hex_15.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_wti_wt
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.wti_wt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:15:02.483964+00:00
-- url     : https://prove2.me/theorems/e115ddae-fa9d-5dbf-b5df-40ba03d754a4
-- title:
--   Twisted Transfer: wti wt
-- statement:
--   The Twisted Transfer construction uses the wti wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwist.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwist.lean#L44-L49

import Definitions.hex_27.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteMatrixTwoEntries
import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Theorems.hex_bd.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr8_wti_wt
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr9_wti_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.wti_wt (L : R.LevelData A r) : L.GG * L.ζi * L.ζbi * (L.ζ * L.ζb * L.GGi) = 1 := by sorry
