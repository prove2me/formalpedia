-- Prove2me | Theorems.hex_e2.hex_bc.Thm_GlobalTheory_eigenSeriesCoeff_succ
-- name    : GlobalTheory.eigenSeriesCoeff_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:15.314136+00:00
-- url     : https://prove2.me/theorems/e2bc9f1f-ee94-4d14-9d42-33844c7cb072
-- title:
--   Global Theory: eigen Series Coeff succ
-- statement:
--   The Global Theory construction uses the eigen Series Coeff succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L12-L16

import Mathlib
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory

theorem GlobalTheory.eigenSeriesCoeff_succ {F : Type} [Field F] (a c : ℕ → F) (k : ℕ) (ha : a (k + 1) ≠ 0) :
    a (k + 1) * eigenSeriesCoeff a c (k + 1)
      = ∑ i ∈ Finset.range (k + 1), c (i + 1) * eigenSeriesCoeff a c (k - i) := by sorry
