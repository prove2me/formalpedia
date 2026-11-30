-- Prove2me | Theorems.hex_fe.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_muPi_eq
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.muPi_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:47.956133+00:00
-- url     : https://prove2.me/theorems/fe3c885f-7bfe-42d8-a6e4-b28b5f524193
-- title:
--   Om: mu Pi eq
-- statement:
--   The Om construction uses the mu Pi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L11-L14

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_48.hex_ea.Thm_Formalism_FourierDecayAlt_P_G5_muPi_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.muPi_eq (β : ℂ) (ι : Type) [Fintype ι] :
    G.muPi β ι = (Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ Fintype.card ι) • (volume : Measure (ι → ℂ)) := by sorry
