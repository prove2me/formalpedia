-- Prove2me | Theorems.hex_df.hex_00.Thm_GlobalTheory_PsCo_PcEF_finDimStable_isSumOfKTypes
-- name    : GlobalTheory.PsCo.PcEF.finDimStable_isSumOfKTypes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:53:11.973891+00:00
-- url     : https://prove2.me/theorems/df0067b2-c681-5468-8fc8-85c39ffb6aef
-- title:
--   Pc EF: fin Dim Stable is Sum Of KTypes
-- statement:
--   The Pc EF construction uses the fin Dim Stable is Sum Of KTypes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinDimStableIsSumOfKTypes.lean#L41-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinDimStableIsSumOfKTypes.lean#L41-L74

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.PsCo.PcEF.finDimStable_isSumOfKTypes : SumTypes := by sorry
