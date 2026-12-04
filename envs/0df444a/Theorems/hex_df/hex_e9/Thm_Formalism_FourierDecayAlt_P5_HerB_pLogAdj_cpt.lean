-- Prove2me | Theorems.hex_df.hex_e9.Thm_Formalism_FourierDecayAlt_P5_HerB_pLogAdj_cpt
-- name    : Formalism.FourierDecayAlt.P5.HerB.pLogAdj_cpt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:51.615152+00:00
-- url     : https://prove2.me/theorems/dfe912c9-53e5-50a9-ac1d-34c63149dc37
-- title:
--   Her B: p Log Adj cpt
-- statement:
--   The Her B construction uses the p Log Adj cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L70-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L70-L131

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.pLogAdj_cpt (f g : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hf0 : (0 : ℂ) ∉ tsupport f)
    (hg : ContDiffOn ℝ 1 g {c | c ≠ 0}) :
    ∫ c, c * NF.dZ f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) =
      -∫ c, f c * conj (conj c * NF.dZb g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) := by sorry
