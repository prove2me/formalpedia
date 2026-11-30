-- Prove2me | Theorems.hex_f1.hex_99.Thm_Formalism_BaseCaseIdentities_Data_one_lt_l
-- name    : Formalism.BaseCaseIdentities.Data.one_lt_l
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:27:51.003275+00:00
-- url     : https://prove2.me/theorems/f1993d0a-5c58-4864-906f-f63a4ac7cbff
-- title:
--   Data: one lt l
-- statement:
--   The Data construction uses the one lt l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusBaseCase/FrobeniusBaseCaseProofs/HasUniqueFixedPoint.lean#L127-L129

import Definitions.hex_87.hex_95.Def_Formalism_FrobeniusBaseCase_Statement
import Definitions.hex_ed.hex_99.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_HasUniqueFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open Formalism Formalism.BaseCaseIdentities
noncomputable section
open Classical
variable {k : Type*} [Field k] {Z : Type*} {C : Type*}
open Formalism.BaseCaseIdentities.Data
variable [Fintype Z] [Fintype C] (D : Data k Z C)

theorem Formalism.BaseCaseIdentities.Data.one_lt_l : 1 < D.l := by sorry
