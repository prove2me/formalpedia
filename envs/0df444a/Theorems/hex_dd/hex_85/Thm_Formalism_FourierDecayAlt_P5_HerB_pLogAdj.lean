-- Prove2me | Theorems.hex_dd.hex_85.Thm_Formalism_FourierDecayAlt_P5_HerB_pLogAdj
-- name    : Formalism.FourierDecayAlt.P5.HerB.pLogAdj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:29:15.029638+00:00
-- url     : https://prove2.me/theorems/dd850898-96e2-5724-b99f-315a60f21bff
-- title:
--   Her B: p Log Adj
-- statement:
--   The Her B construction uses the p Log Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormCDZPsiCLe.lean#L97-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormCDZPsiCLe.lean#L97-L156

import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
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

theorem Formalism.FourierDecayAlt.P5.HerB.pLogAdj (f g : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f {c | c ≠ 0}) (hg : ContDiffOn ℝ 1 g {c | c ≠ 0})
    (h0 : Integrable (fun c => f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ)))
    (h1 : Integrable (fun c => c * NF.dZ f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ)))
    (h2 : Integrable (fun c => f c * conj (conj c * NF.dZb g c) / ((‖c‖ ^ 2 : ℝ) : ℂ))) :
    ∫ c, c * NF.dZ f c * conj (g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) =
      -∫ c, f c * conj (conj c * NF.dZb g c) / ((‖c‖ ^ 2 : ℝ) : ℂ) := by sorry
