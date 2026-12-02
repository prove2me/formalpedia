-- Prove2me | Theorems.hex_e7.hex_e3.Thm_GlobalTheory_EigenPartialSum_abs_sum_eigenvalues_le
-- name    : GlobalTheory.EigenPartialSum.abs_sum_eigenvalues_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:52:46.981045+00:00
-- url     : https://prove2.me/theorems/e7e3fa8e-fbca-4c47-b581-6ad4ee4dd762
-- title:
--   Eigen Partial Sum: abs sum eigenvalues le
-- statement:
--   The Eigen Partial Sum construction uses the abs sum eigenvalues le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L68-L93

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum

theorem GlobalTheory.EigenPartialSum.abs_sum_eigenvalues_le : ∀ (n : ℕ) (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Y.IsHermitian), inP ε Y → ∀ J : Finset (Fin n), |∑ j ∈ J, hY.eigenvalues j| ≤
      Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card
        (univ.filter fun a => ε a = false).card : ℕ) : ℝ)) * Real.sqrt (hs Y) := by sorry
