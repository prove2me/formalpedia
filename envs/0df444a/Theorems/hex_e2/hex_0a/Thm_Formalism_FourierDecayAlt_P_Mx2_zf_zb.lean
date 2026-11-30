-- Prove2me | Theorems.hex_e2.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zb
-- name    : Formalism.FourierDecayAlt.P.Mx2.zf_zb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:05:34.533796+00:00
-- url     : https://prove2.me/theorems/e20ad520-4c0a-49a3-af01-b2ae63b90a4d
-- title:
--   Mx2: zf zb
-- statement:
--   The Mx2 construction uses the zf zb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L272-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L272-L272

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

theorem Formalism.FourierDecayAlt.P.Mx2.zf_zb : ZF (coord vzb : Fn r) := by sorry
