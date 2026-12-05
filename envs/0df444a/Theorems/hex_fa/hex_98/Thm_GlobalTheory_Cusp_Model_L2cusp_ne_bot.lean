-- Prove2me | Theorems.hex_fa.hex_98.Thm_GlobalTheory_Cusp_Model_L2cusp_ne_bot
-- name    : GlobalTheory.Cusp.Model.L2cusp_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:18.919504+00:00
-- url     : https://prove2.me/theorems/fa9806cf-2761-5cf2-91da-4a2169804047
-- title:
--   Model: L2cusp ne bot
-- statement:
--   The Model construction uses the L2cusp ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L129-L130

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]

theorem GlobalTheory.Cusp.Model.L2cusp_ne_bot (h : wittIndex V = 0) : L2cusp V μ ≠ ⊥ := by sorry
