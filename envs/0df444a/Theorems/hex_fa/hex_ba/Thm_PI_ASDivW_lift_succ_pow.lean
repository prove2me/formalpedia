-- Prove2me | Theorems.hex_fa.hex_ba.Thm_PI_ASDivW_lift_succ_pow
-- name    : PI.ASDivW.lift_succ_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:04:09.205428+00:00
-- url     : https://prove2.me/theorems/faba3a4f-5afc-4077-bae6-8eac3c30c265
-- title:
--   ASDiv W: lift succ pow
-- statement:
--   The ASDiv W construction uses the lift succ pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TiltedDivisibility/TiltDivOfGeneral.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TiltedDivisibility/TiltDivOfGeneral.lean#L22-L23

import Mathlib
import Definitions.hex_aa.hex_a1.Def_Formalism_PeriodIntegrals_ArtSch
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_df.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TiltedDivisibility_TiltDivOfGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ASDivW
open scoped NNReal
open Ideal
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]

theorem PI.ASDivW.lift_succ_pow (u : PreTilt O p) (m : ℕ) : lift u (m + 1) ^ p = lift u m := by sorry
