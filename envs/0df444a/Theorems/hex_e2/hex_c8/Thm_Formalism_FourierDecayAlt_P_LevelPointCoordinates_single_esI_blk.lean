-- Prove2me | Theorems.hex_e2.hex_c8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_esI_blk
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_esI_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:24.003043+00:00
-- url     : https://prove2.me/theorems/e2c84d25-82b4-5ffe-b446-3ed9eaa74116
-- title:
--   Level Point Coordinates: single es I blk
-- statement:
--   The Level Point Coordinates construction uses the single es I blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L82-L94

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
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_esI_blk (hj : j + 1 ≤ r) (x y : Fin (j + 1)) :
    Matrix.single (esI k r ⟨x.val, by omega⟩) (esI k r ⟨y.val, by omega⟩) (1 : ℂ) =
      D.castM (by omega : j + 1 + (r - (j + 1)) = r) (U.blk3 0 0 0 0 0 0 0 0 (Matrix.single x.rev y.rev 1)) := by sorry
