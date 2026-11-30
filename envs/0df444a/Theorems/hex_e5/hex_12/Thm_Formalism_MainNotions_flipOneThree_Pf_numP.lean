-- Prove2me | Theorems.hex_e5.hex_12.Thm_Formalism_MainNotions_flipOneThree_Pf_numP
-- name    : Formalism.MainNotions.flipOneThree.Pf.numP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:02:15.858133+00:00
-- url     : https://prove2.me/theorems/e512f430-ae06-5871-baab-405c4d102407
-- title:
--   Pf: num P
-- statement:
--   The Pf construction uses the num P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DetFactsP.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DetFactsP.lean#L59-L85

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_60.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ImportsAlt
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_b5.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
open scoped TensorProduct

theorem Formalism.MainNotions.flipOneThree.Pf.numP : NumP := by sorry
