-- Prove2me | Theorems.hex_e7.hex_24.Thm_GlobalTheory_CrysPrism_DpGood_fact_dvd
-- name    : GlobalTheory.CrysPrism.DpGood.fact_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:03.955564+00:00
-- url     : https://prove2.me/theorems/e72447ae-b408-5c28-8cae-1448e4846d99
-- title:
--   Dp Good: fact dvd
-- statement:
--   The Dp Good construction uses the fact dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerMonomialFrobeniusCongrPow.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerMonomialFrobeniusCongrPow.lean#L32-L42

import Mathlib
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerMonomialFrobeniusCongrPow
import Theorems.hex_9f.hex_f9.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_fact_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.DpGood

theorem GlobalTheory.CrysPrism.DpGood.fact_dvd (l q M : ℕ) (hl : 1 ≤ l) (hq : 1 ≤ q) (hM : l * q ≤ M) :
    ∃ G : ℕ, M.factorial = q.factorial ^ l * l * G := by sorry
