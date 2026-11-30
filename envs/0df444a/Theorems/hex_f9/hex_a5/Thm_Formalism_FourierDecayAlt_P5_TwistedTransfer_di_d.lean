-- Prove2me | Theorems.hex_f9.hex_a5.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_di_d
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.di_d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:16:18.14772+00:00
-- url     : https://prove2.me/theorems/f9a5c411-1772-5f07-a30f-04f504f89a11
-- title:
--   Twisted Transfer: di d
-- statement:
--   The Twisted Transfer construction uses the di d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwist.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockTwist.lean#L59-L71

import Definitions.hex_27.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteMatrixTwoEntries
import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Theorems.hex_c7.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr8_di_d
import Theorems.hex_21.hex_08.Thm_Formalism_FourierDecayAlt_P_Fr9_di_d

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

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.di_d (L : R.LevelData A r) (fr : Fr.FrameData S A) (hc : fr.ci * fr.c = 1) : fr.di L * fr.d L = 1 := by sorry
