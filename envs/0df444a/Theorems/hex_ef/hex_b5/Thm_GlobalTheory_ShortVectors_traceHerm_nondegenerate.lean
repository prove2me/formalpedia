-- Prove2me | Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ShortVectors_traceHerm_nondegenerate
-- name    : GlobalTheory.ShortVectors.traceHerm_nondegenerate
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:15:12.775313+00:00
-- url     : https://prove2.me/theorems/efb5d41d-c3ae-4c69-b637-8fdcf4b0dd89
-- title:
--   Short Vectors: trace Herm nondegenerate
-- statement:
--   The Short Vectors construction uses the trace Herm nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/TraceHermNondegenerate.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/TraceHermNondegenerate.lean#L199-L212

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_77.hex_87.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Transference
import Definitions.hex_b0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingHermSelf
import Definitions.hex_04.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocalizedModuleSubtype
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open GlobalTheory
open GlobalTheory.ShortVectors
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ShortVectors.traceHerm_nondegenerate (n : ℕ) : (traceHerm (E := E) n).Nondegenerate := by sorry
