-- Prove2me | Theorems.hex_ee.hex_e5.Thm_GlobalTheory_T_isClosedEmbedding_diagOneGeneralLinearEmbedding
-- name    : GlobalTheory.T.isClosedEmbedding_diagOneGeneralLinearEmbedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:34:02.748985+00:00
-- url     : https://prove2.me/theorems/eee5e30f-bdb9-4f14-b1f0-47d94c691172
-- title:
--   T: is Closed Embedding diag One General Linear Embedding
-- statement:
--   The T construction uses the is Closed Embedding diag One General Linear Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClosedEmbeddingDiagOneGeneralLinearEmbeddingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsClosedEmbeddingDiagOneGeneralLinearEmbeddingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneGeneralLinearEmbedding
import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneGeneralLinearEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosedEmbedding_diagOneGeneralLinearEmbedding : ∀ (F : Type) [NontriviallyNormedField F] (r : ℕ), Topology.IsClosedEmbedding (GlobalTheory.JR.Step.emb r F) := by sorry
