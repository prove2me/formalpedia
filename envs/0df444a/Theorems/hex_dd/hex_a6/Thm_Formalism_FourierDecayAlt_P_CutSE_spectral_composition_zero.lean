-- Prove2me | Theorems.hex_dd.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_composition_zero
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_composition_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:12:06.152475+00:00
-- url     : https://prove2.me/theorems/dda6c85e-0545-5677-88b0-d79078f25ae4
-- title:
--   Cut SE: spectral composition zero
-- statement:
--   The Cut SE construction uses the spectral composition zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L279-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralCompositionZero.lean#L279-L325

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Comp0

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_composition_zero : RDSComp0 := by sorry
