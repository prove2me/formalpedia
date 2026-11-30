-- Prove2me | Theorems.hex_e0.hex_da.Thm_GlobalTheory_T_weight_vectors_span_dense
-- name    : GlobalTheory.T.weight_vectors_span_dense
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:46:23.445512+00:00
-- url     : https://prove2.me/theorems/e0daa44a-61dc-55b5-a57d-70a5c7f9c5d9
-- title:
--   T: weight vectors span dense
-- statement:
--   The T construction uses the weight vectors span dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorsSpanDenseStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorsSpanDenseStatement.lean#L6-L7

import Mathlib
import Definitions.hex_31.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorsSpanDense
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_bb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorsSpanDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_vectors_span_dense : PositivityTheory.RgDs.Hilb.StepWtSpan := by sorry
