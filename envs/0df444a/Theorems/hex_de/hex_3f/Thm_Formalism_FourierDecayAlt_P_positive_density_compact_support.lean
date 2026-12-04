-- Prove2me | Theorems.hex_de.hex_3f.Thm_Formalism_FourierDecayAlt_P_positive_density_compact_support
-- name    : Formalism.FourierDecayAlt.P.positive_density_compact_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:57:01.327745+00:00
-- url     : https://prove2.me/theorems/de3fb914-d731-519d-ae8f-bb0956514292
-- title:
--   P: positive density compact support
-- statement:
--   The P construction uses the positive density compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityCompactSupport.lean#L138-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityCompactSupport.lean#L138-L227

import Definitions.hex_7e.hex_2b.Def_Formalism_HermitianCurvature_StatementJCCpt
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_95.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx4 Formalism.FourierDecayAlt.P.JCx5

theorem Formalism.FourierDecayAlt.P.positive_density_compact_support : Formalism.FourierDecayAlt.JC.PosDensityCpt := by sorry
