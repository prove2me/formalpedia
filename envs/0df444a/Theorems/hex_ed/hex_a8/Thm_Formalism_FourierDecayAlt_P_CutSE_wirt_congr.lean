-- Prove2me | Theorems.hex_ed.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutSE_wirt_congr
-- name    : Formalism.FourierDecayAlt.P.CutSE.wirt_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:35.18386+00:00
-- url     : https://prove2.me/theorems/eda8ff04-b475-5b80-b3a0-70c3e3c0d8e9
-- title:
--   Cut SE: wirt congr
-- statement:
--   The Cut SE construction uses the wirt congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L34-L35

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD

theorem Formalism.FourierDecayAlt.P.CutSE.wirt_congr {f g : ℂ → ℂ} {t : ℂ} (b : Bool) (h : f =ᶠ[𝓝 t] g) : CutSE.wirt b f t = CutSE.wirt b g t := by sorry
