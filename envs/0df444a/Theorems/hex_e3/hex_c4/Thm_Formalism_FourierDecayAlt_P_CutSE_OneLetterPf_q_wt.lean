-- Prove2me | Theorems.hex_e3.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_q_wt
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.q_wt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:17.111972+00:00
-- url     : https://prove2.me/theorems/e3c40ddb-a5e5-5f26-9ebf-0804b0467cb2
-- title:
--   One Letter Pf: q wt
-- statement:
--   The One Letter Pf construction uses the q wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L485-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L485-L490

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.q_wt (s : ℂ) (hs : s ≠ 0) : s * conj s * ((‖s‖ ^ (-2 : ℤ) : ℝ) : ℂ) = 1 := by sorry
