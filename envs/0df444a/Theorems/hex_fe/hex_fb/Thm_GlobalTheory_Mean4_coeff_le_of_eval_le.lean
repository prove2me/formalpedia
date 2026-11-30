-- Prove2me | Theorems.hex_fe.hex_fb.Thm_GlobalTheory_Mean4_coeff_le_of_eval_le
-- name    : GlobalTheory.Mean4.coeff_le_of_eval_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:30.019737+00:00
-- url     : https://prove2.me/theorems/fefb3f09-3d1e-5b02-b834-70ac7f191e8e
-- title:
--   Mean4: coeff le of eval le
-- statement:
--   The Mean4 construction uses the coeff le of eval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfIsOpen.lean#L22-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPolynomialEqZeroOfIsOpen.lean#L22-L71

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.coeff_le_of_eval_le (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) (U : Set (σ → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MvPolynomial σ ℝ) (e : ℝ), P.totalDegree ≤ d →
      (∀ x ∈ U, |eval x P| ≤ e) → ∀ m, |P.coeff m| ≤ C * e := by sorry
