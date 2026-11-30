-- Prove2me | Theorems.hex_e6.hex_49.Thm_GlobalTheory_CompanionTheory_ZjScalar_sum_card_mul_modExp
-- name    : GlobalTheory.CompanionTheory.ZjScalar.sum_card_mul_modExp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:32:31.928365+00:00
-- url     : https://prove2.me/theorems/e649eff1-9fc7-582c-8de8-0ec26447a46c
-- title:
--   Zj Scalar: sum card mul mod Exp
-- statement:
--   The Zj Scalar construction uses the sum card mul mod Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastBlockCentralScalarModulusOne.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastBlockCentralScalarModulusOne.lean#L9-L17

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_97.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZjScalar

theorem GlobalTheory.CompanionTheory.ZjScalar.sum_card_mul_modExp {h : ℕ} (d : Fin h → ℕ) :
    ∑ a, (d a : ℤ) * modExp (fun a => Fin (d a)) a = 0 := by sorry
