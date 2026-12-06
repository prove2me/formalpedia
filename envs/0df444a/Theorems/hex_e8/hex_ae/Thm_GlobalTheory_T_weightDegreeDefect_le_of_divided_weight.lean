-- Prove2me | Theorems.hex_e8.hex_ae.Thm_GlobalTheory_T_weightDegreeDefect_le_of_divided_weight
-- name    : GlobalTheory.T.weightDegreeDefect_le_of_divided_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:39:32.995426+00:00
-- url     : https://prove2.me/theorems/e8aec247-c6a7-5e94-b2ad-dc4dbeb3e5e2
-- title:
--   T: weight Degree Defect le of divided weight
-- statement:
--   The T construction uses the weight Degree Defect le of divided weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightDegreeDefectLeOfDividedWeightStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightDegreeDefectLeOfDividedWeightStatement.lean#L10-L11

import Mathlib
import Definitions.hex_34.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeDefectLeOfDividedWeight
import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubProdLeSumOfLe
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_1f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightNodesFarAndSpread
import Definitions.hex_53.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeDefectLeOfDividedWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weightDegreeDefect_le_of_divided_weight : ∀ (ι : Type) [Fintype ι] (N : ℕ) (W : GlobalTheory.MeanTop.Wts ι N) (H : ℝ), W.Hyp → W.IsDiv → (∀ τ, StrictAnti (W.u1 τ)) → (∀ τ, 0 < W.w τ) → 4 * ((W.c0 : ℝ) + 2 * N + W.T + W.Dd + 1) ≤ H → 24 * (N : ℝ) * W.T ≤ H → (∀ τ (a b : Fin N), (b : ℕ) = a + 1 → (b : ℕ) = W.p → H ≤ ((W.u τ a - W.u τ b : ℤ) : ℝ)) → GlobalTheory.CompHt.rhoOf W.u' W.u1 ≤ 3 * N * ∑ τ, ((N : ℝ) * N * (2 * ((W.T : ℝ) + W.Dd + 1)) / H + 2 * N * N * W.T / W.w τ) := by sorry
