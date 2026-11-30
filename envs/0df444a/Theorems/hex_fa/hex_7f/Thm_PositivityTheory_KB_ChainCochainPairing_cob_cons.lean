-- Prove2me | Theorems.hex_fa.hex_7f.Thm_PositivityTheory_KB_ChainCochainPairing_cob_cons
-- name    : PositivityTheory.KB.ChainCochainPairing.cob_cons
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:34:38.136271+00:00
-- url     : https://prove2.me/theorems/fa7f4e0c-fdca-441c-8e57-37aa8477e6c3
-- title:
--   Chain Cochain Pairing: cob cons
-- statement:
--   The Chain Cochain Pairing construction uses the cob cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L59-L69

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

theorem PositivityTheory.KB.ChainCochainPairing.cob_cons {m : ℕ} (F : (Fin (m + 2) → Y) → ℝ) (v : Y) (x : Fin (m + 2) → Y) :
    cob F (Fin.cons v x) = F x - cob (fun u => F (Fin.cons v u)) x := by sorry
