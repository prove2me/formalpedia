-- Prove2me | Theorems.hex_ee.hex_3a.Thm_PI_OrbBoundFW_tsum_le_tsum_of_nonneg_le
-- name    : PI.OrbBoundFW.tsum_le_tsum_of_nonneg_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:15.150469+00:00
-- url     : https://prove2.me/theorems/ee3a3a1a-c6fc-53e4-a9a5-158e9fda159f
-- title:
--   Orb Bound FW: tsum le tsum of nonneg le
-- statement:
--   The Orb Bound FW construction uses the tsum le tsum of nonneg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L82-L87

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.tsum_le_tsum_of_nonneg_le {f g : ℕ → ℝ} (hf0 : ∀ e, 0 ≤ f e) (hle : ∀ e, f e ≤ g e) (hg : Summable g) :
    ∑' e, f e ≤ ∑' e, g e := by sorry
