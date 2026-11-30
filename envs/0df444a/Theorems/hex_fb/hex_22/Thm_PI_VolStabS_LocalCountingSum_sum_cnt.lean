-- Prove2me | Theorems.hex_fb.hex_22.Thm_PI_VolStabS_LocalCountingSum_sum_cnt
-- name    : PI.VolStabS.LocalCountingSum.sum_cnt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:58:53.396482+00:00
-- url     : https://prove2.me/theorems/fb22c3df-6743-5d5f-afb6-8eeee4c7d6d5
-- title:
--   Local Counting Sum: sum cnt
-- statement:
--   The Local Counting Sum construction uses the sum cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L17-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L17-L59

import Mathlib
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSt
import Definitions.hex_d9.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors
open PI.VolStabS.LocalCountingSum
variable (K : Type) [Field K] [NumberField K]

theorem PI.VolStabS.LocalCountingSum.sum_cnt (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, cnt K k =
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) := by sorry
