-- Prove2me | Theorems.hex_db.hex_93.Thm_Formalism_FourierDecayAlt_P5_HerB_dZb_div
-- name    : Formalism.FourierDecayAlt.P5.HerB.dZb_div
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:04:00.327643+00:00
-- url     : https://prove2.me/theorems/db936697-3ce7-500c-a0c1-b0ea5d4db860
-- title:
--   Her B: d Zb div
-- statement:
--   The Her B construction uses the d Zb div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L24-L34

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

theorem Formalism.FourierDecayAlt.P5.HerB.dZb_div {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (h : DifferentiableAt ℝ g c) :
    NF.dZb (fun w => g w / w) c = NF.dZb g c / c := by sorry
