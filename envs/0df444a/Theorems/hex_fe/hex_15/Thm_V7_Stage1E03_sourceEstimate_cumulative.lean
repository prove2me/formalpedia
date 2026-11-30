-- Prove2me | Theorems.hex_fe.hex_15.Thm_V7_Stage1E03_sourceEstimate_cumulative
-- name    : V7.Stage1E03.sourceEstimate_cumulative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:09.937518+00:00
-- url     : https://prove2.me/theorems/fe156e65-995d-46ec-a14a-5e7a7b369fda
-- title:
--   Stage1 E03: source Estimate cumulative
-- statement:
--   The Stage1 E03 construction uses the source Estimate cumulative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/SourceData.lean#L65-L82
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/SourceData.lean#L65-L82

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03

theorem V7.Stage1E03.sourceEstimate_cumulative (oracle : PairOracle d) (M : ℝ)
    (x0 : Point d) : ∀ k,
    (sourceEstimateState oracle M x0 k).cumulativeGradient =
      fun j => ∑ i ∈ Finset.range k,
        O3.euclideanWeight (O3.euclideanA i) *
          oracle.gradient (estimateQuery M x0 i
            (sourceEstimateState oracle M x0 i)) j := by sorry
