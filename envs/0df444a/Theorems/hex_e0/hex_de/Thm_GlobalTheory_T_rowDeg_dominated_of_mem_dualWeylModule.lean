-- Prove2me | Theorems.hex_e0.hex_de.Thm_GlobalTheory_T_rowDeg_dominated_of_mem_dualWeylModule
-- name    : GlobalTheory.T.rowDeg_dominated_of_mem_dualWeylModule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:38:03.459801+00:00
-- url     : https://prove2.me/theorems/e0deb99a-e58e-4042-a015-02cb056befbc
-- title:
--   T: row Deg dominated of mem dual Weyl Module
-- statement:
--   The T construction uses the row Deg dominated of mem dual Weyl Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowDegDominatedOfMemDualWeylModuleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowDegDominatedOfMemDualWeylModuleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ab.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModule
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_65.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowDegDominatedOfMemDualWeylModuleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rowDeg_dominated_of_mem_dualWeylModule : ∀ (k : Type) [Field k] (N : ℕ) (ν : Fin N → ℕ), ∀ f ∈ dualWeyl k N N ν, ∀ m ∈ f.support, (∀ j : ℕ, (∑ a : Fin N with a.val < j, rowDeg m a) ≤ ∑ a : Fin N with a.val < j, ν a) ∧ ∑ a, rowDeg m a = ∑ a, ν a := by sorry
