-- Prove2me | Theorems.hex_fc.hex_20.Thm_Formalism_FourierDecayAlt_P_CutHLMZ_dmin_zero
-- name    : Formalism.FourierDecayAlt.P.CutHLMZ.dmin_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:24.994582+00:00
-- url     : https://prove2.me/theorems/fc204b3f-f6c0-50f9-86ba-7c606e7940ca
-- title:
--   Cut HLMZ: dmin zero
-- statement:
--   The Cut HLMZ construction uses the dmin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusZeroOfParts.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusZeroOfParts.lean#L14-L17

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_49.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusZeroOfParts
import Theorems.hex_04.hex_cc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_dmin_zero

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHLMZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutHLMZ.dmin_zero (z z' : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (h : 0 < r + 2) :
    Dmin k r z z' g ⟨0, h⟩ = 1 := by sorry
