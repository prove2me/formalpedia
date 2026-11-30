-- Prove2me | Theorems.hex_ff.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx2_t_LevelSizesJoint
-- name    : Formalism.FourierDecayAlt.P.Jx2.t_LevelSizesJoint
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:16:24.506907+00:00
-- url     : https://prove2.me/theorems/ff32d6bf-623d-431c-9263-25a051e8a939
-- title:
--   Jx2: t Level Sizes Joint
-- statement:
--   The Jx2 construction uses the t Level Sizes Joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSizesJointMean.lean#L168-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSizesJointMean.lean#L168-L297

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx2
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped nonZeroDivisors ComplexConjugate

theorem Formalism.FourierDecayAlt.P.Jx2.t_LevelSizesJoint : LevelSizesJoint := by sorry
