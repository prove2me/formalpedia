-- Prove2me | Theorems.hex_f9.hex_33.Thm_GlobalTheory_Cusp_Model_wittIndex_four
-- name    : GlobalTheory.Cusp.Model.wittIndex_four
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:24.43748+00:00
-- url     : https://prove2.me/theorems/f9337368-b466-5d8c-a1fd-81671d6e4520
-- title:
--   Model: witt Index four
-- statement:
--   The Model construction uses the witt Index four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L176-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L176-L179

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Cusp.Model.wittIndex_four (D : D7) : wittIndex (four D) = 2 := by sorry
