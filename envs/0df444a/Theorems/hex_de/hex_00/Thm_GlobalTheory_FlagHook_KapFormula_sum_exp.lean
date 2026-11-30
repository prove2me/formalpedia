-- Prove2me | Theorems.hex_de.hex_00.Thm_GlobalTheory_FlagHook_KapFormula_sum_exp
-- name    : GlobalTheory.FlagHook.KapFormula.sum_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:18.260912+00:00
-- url     : https://prove2.me/theorems/de0011c7-3e2a-48a4-b16f-0fa81c271204
-- title:
--   Kap Formula: sum exp
-- statement:
--   The Kap Formula construction uses the sum exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L49-L59

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula

theorem GlobalTheory.FlagHook.KapFormula.sum_exp {ι : Type} [Fintype ι] [DecidableEq ι] (N k r : ℕ) (τ : ι) (hr : r < k)
    (hk : k ≤ N) :
    ∑ t : ι, ∑ c, (if t = τ then hookRho N k r else rho N) c = dimFl ι N + k := by sorry
