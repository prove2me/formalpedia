-- Prove2me | Theorems.hex_f0.hex_a6.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_sum_single_last
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.sum_single_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:52.220734+00:00
-- url     : https://prove2.me/theorems/f0a678c9-3001-54aa-86a1-939509b465c1
-- title:
--   Level Point Coordinates: sum single last
-- statement:
--   The Level Point Coordinates construction uses the sum single last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L199-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L199-L223

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.sum_single_last (a : Fin j → ℂ) :
    (∑ c : Fin j, a c • Matrix.single (Fin.last j) c.castSucc (1 : ℂ)) =
      U.blk2 0 0 (Matrix.of fun (_ : Fin 1) c => a c) 0 := by sorry
