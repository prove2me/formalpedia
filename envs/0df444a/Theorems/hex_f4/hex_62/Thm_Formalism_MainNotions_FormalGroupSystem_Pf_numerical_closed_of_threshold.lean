-- Prove2me | Theorems.hex_f4.hex_62.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numerical_closed_of_threshold
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.numerical_closed_of_threshold
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:03:50.071054+00:00
-- url     : https://prove2.me/theorems/f4621e9f-5a4e-59c0-84d7-9db7579db839
-- title:
--   Pf: numerical closed of threshold
-- statement:
--   The Pf construction uses the numerical closed of threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalFamilyOfThreshold.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalFamilyOfThreshold.lean#L21-L24

import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.numerical_closed_of_threshold (C₀ : ℝ) (h9 : 9 ≤ C₀) (h : nc_Need3 C₀) : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform := by sorry
