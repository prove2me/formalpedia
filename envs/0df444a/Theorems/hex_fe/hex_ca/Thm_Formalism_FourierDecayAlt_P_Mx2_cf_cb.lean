-- Prove2me | Theorems.hex_fe.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx2_cf_cb
-- name    : Formalism.FourierDecayAlt.P.Mx2.cf_cb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:06:28.651015+00:00
-- url     : https://prove2.me/theorems/feca661a-83e4-4719-bf1c-2a565ce303b4
-- title:
--   Mx2: cf cb
-- statement:
--   The Mx2 construction uses the cf cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L285-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L285-L285

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Mx2.cf_cb (m : Fin r) : CF (coord (vcb m) : Fn r) := by sorry
