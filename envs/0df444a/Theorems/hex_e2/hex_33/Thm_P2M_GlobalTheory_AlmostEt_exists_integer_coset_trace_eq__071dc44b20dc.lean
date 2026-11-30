-- Prove2me | Theorems.hex_e2.hex_33.Thm_P2M_GlobalTheory_AlmostEt_exists_integer_coset_trace_eq__071dc44b20dc
-- name    : P2M_GlobalTheory_AlmostEt_exists_integer_coset_trace_eq__071dc44b20dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:36:32.419487+00:00
-- url     : https://prove2.me/theorems/e233d089-db8f-529f-85d0-6438b3d0393e
-- title:
--   P2 M Global Theory Almost Et exists integer coset trace eq  071dc44b20dc: P2 M Global Theory Almost Et exists integer coset trace eq  071dc44b20dc
-- statement:
--   The P2 M Global Theory Almost Et exists integer coset trace eq  071dc44b20dc construction uses the P2 M Global Theory Almost Et exists integer coset trace eq  071dc44b20dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegerCosetRepresentativeTraceEqOfLtOne.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegerCosetRepresentativeTraceEqOfLtOne.lean#L53-L54

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEqStatement
import Definitions.hex_1c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerCosetRepresentativeTraceEqOfLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem P2M_GlobalTheory_AlmostEt_exists_integer_coset_trace_eq__071dc44b20dc : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ (U : Subgroup G) [Fintype (G ⧸ U)], AlmostSep v U → ∀ e : L, (∀ g : G, g • e = e) → v e < 1 → ∃ y ∈ Fix L U, v y ≤ 1 ∧ cosetTrace U y = e := by sorry

alias «GlobalTheory».«AlmostEt».«exists_integer_coset_trace_eq'» := P2M_GlobalTheory_AlmostEt_exists_integer_coset_trace_eq__071dc44b20dc
