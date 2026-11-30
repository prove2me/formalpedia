-- Prove2me | Theorems.hex_f3.hex_ae.Thm_PI_VolStabSW_FiniteFieldCounting_sum_exp
-- name    : PI.VolStabSW.FiniteFieldCounting.sum_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:06:17.006355+00:00
-- url     : https://prove2.me/theorems/f3aedefd-dacc-4795-85f7-d8a8ac47bee0
-- title:
--   Finite Field Counting: sum exp
-- statement:
--   The Finite Field Counting construction uses the sum exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFT.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFT.lean#L50-L63

import Mathlib
import Definitions.hex_f1.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFS
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open PI.VolStabSW.FiniteFieldCounting

theorem PI.VolStabSW.FiniteFieldCounting.sum_exp (M : ℕ) : ∀ a, a ≤ M →
    ∑ j ∈ Finset.range a, (2 * (M - j) - 1) = 2 * M * a - a ^ 2 := by sorry
