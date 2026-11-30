-- Prove2me | Theorems.hex_f9.hex_99.Thm_PositivityTheory_KB_ChainCochainPairing_pr_zero
-- name    : PositivityTheory.KB.ChainCochainPairing.pr_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:50.87479+00:00
-- url     : https://prove2.me/theorems/f999fdc4-75c7-441f-b665-993bd1b8c24a
-- title:
--   Chain Cochain Pairing: pr zero
-- statement:
--   The Chain Cochain Pairing construction uses the pr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L25-L28

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}

theorem PositivityTheory.KB.ChainCochainPairing.pr_zero (n : ℕ) (a b : Fin n → Y) : pr n (fun _ => 0) a b = 0 := by sorry
