-- Prove2me | Theorems.hex_e8.hex_bd.Thm_Formalism_FN_minkowskiIIUpper
-- name    : Formalism.FN.minkowskiIIUpper
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:42:10.142087+00:00
-- url     : https://prove2.me/theorems/e8bd0a51-dcc4-4be7-a96f-fd0be7f13452
-- title:
--   FN: minkowski IIUpper
-- statement:
--   The FN construction uses the minkowski IIUpper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SuccessiveMinima/MinkowskiIIUpper.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SuccessiveMinima/MinkowskiIIUpper.lean#L14-L16

import Definitions.hex_fd.hex_b5.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MinkCore
import Definitions.hex_14.hex_50.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjLevel
import Definitions.hex_fb.hex_01.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjScale
import Definitions.hex_76.hex_19.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_SuccMin
import Definitions.hex_78.hex_51.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_AdaptedBasis
import Definitions.hex_52.hex_71.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MeasureEqCovolumeMulVolumeImage
import Definitions.hex_89.hex_a5.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NewtonSlope
import Definitions.hex_0e.hex_ff.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MinkowskiIILowerOf
import Definitions.hex_30.hex_45.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NPWDivision
import Definitions.hex_8d.hex_50.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NPUnit
import Definitions.hex_61.hex_2b.Def_Formalism_SuccessiveMinima_MinkowskiIIUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FN

theorem Formalism.FN.minkowskiIIUpper : MinkowskiIIUpper := by sorry
