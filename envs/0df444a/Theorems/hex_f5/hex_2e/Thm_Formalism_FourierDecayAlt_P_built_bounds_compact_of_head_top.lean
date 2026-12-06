-- Prove2me | Theorems.hex_f5.hex_2e.Thm_Formalism_FourierDecayAlt_P_built_bounds_compact_of_head_top
-- name    : Formalism.FourierDecayAlt.P.built_bounds_compact_of_head_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:18:38.386488+00:00
-- url     : https://prove2.me/theorems/f52e6893-73cf-5451-bd33-b7bc3b0b8a47
-- title:
--   P: built bounds compact of head top
-- statement:
--   The P construction uses the built bounds compact of head top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfHeadTop.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfHeadTop.lean#L14-L18

import Definitions.hex_8c.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfLeaves
import Definitions.hex_27.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfPlace
import Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_93.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopLocalBuiltPlaces
import Definitions.hex_77.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatioAlt
import Definitions.hex_83.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeTop
import Definitions.hex_95.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegLift
import Definitions.hex_dc.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfHeadTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.built_bounds_compact_of_head_top (hH : Formalism.FourierDecayAlt.KB.HeadTop) : Formalism.FourierDecayAlt.KB.BuiltBounds2Cpt := by sorry
