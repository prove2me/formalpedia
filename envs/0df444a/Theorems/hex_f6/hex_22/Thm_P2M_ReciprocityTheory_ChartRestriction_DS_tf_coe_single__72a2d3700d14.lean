-- Prove2me | Theorems.hex_f6.hex_22.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_tf_coe_single__72a2d3700d14
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_tf_coe_single__72a2d3700d14
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:56:28.391657+00:00
-- url     : https://prove2.me/theorems/f6224a81-09b0-59df-9805-2cb16a2997eb
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS tf coe single  72a2d3700d14: P2 M Reciprocity Theory Chart Restriction DS tf coe single  72a2d3700d14
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS tf coe single  72a2d3700d14 construction uses the P2 M Reciprocity Theory Chart Restriction DS tf coe single  72a2d3700d14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L89-L94

import Definitions.hex_53.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaB
import Definitions.hex_44.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaD
import Definitions.hex_d7.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaE
import Definitions.hex_ca.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaG
import Definitions.hex_5f.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_tf_coe_single__72a2d3700d14 {D : Submodule ℂ H} (c : Fin n) (y : D) :
    (fun i => (((Pi.single c y : Fin n → D) i : D) : H)) = Pi.single c (y : H) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«tf_coe_single'» := P2M_ReciprocityTheory_ChartRestriction_DS_tf_coe_single__72a2d3700d14
