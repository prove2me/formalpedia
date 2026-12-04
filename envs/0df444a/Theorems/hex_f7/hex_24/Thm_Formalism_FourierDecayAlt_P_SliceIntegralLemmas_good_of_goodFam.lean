-- Prove2me | Theorems.hex_f7.hex_24.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_of_goodFam
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_of_goodFam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:52:01.009861+00:00
-- url     : https://prove2.me/theorems/f7247016-7451-5f27-a072-674aba2c6785
-- title:
--   Slice Integral Lemmas: good of good Fam
-- statement:
--   The Slice Integral Lemmas construction uses the good of good Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneVariableLettersUnderIntegral.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneVariableLettersUnderIntegral.lean#L12-L16

import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_0c.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneVariableLettersUnderIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.good_of_goodFam {E X S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Φ : X → S → V1 E} (h : CutHB.GoodFam Φ) (e : S) : Good (fun v => Φ v e) := by sorry
