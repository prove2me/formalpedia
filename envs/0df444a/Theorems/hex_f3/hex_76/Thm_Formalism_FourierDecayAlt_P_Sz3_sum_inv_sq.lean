-- Prove2me | Theorems.hex_f3.hex_76.Thm_Formalism_FourierDecayAlt_P_Sz3_sum_inv_sq
-- name    : Formalism.FourierDecayAlt.P.Sz3.sum_inv_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:36:08.560489+00:00
-- url     : https://prove2.me/theorems/f37634da-5c16-48eb-9b92-1db151f47876
-- title:
--   Sz3: sum inv sq
-- statement:
--   The Sz3 construction uses the sum inv sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VandermondeRatioHarmonic.lean#L346-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VandermondeRatioHarmonic.lean#L346-L347

import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Sz3
open Finset Formalism.FourierDecayAlt.Sz

theorem Formalism.FourierDecayAlt.P.Sz3.sum_inv_sq (n : ℕ) : ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by sorry
