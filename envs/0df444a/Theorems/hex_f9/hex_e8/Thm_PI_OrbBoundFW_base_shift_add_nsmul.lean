-- Prove2me | Theorems.hex_f9.hex_e8.Thm_PI_OrbBoundFW_base_shift_add_nsmul
-- name    : PI.OrbBoundFW.base_shift_add_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:25:02.375052+00:00
-- url     : https://prove2.me/theorems/f9e8def7-fcd2-4349-a5c6-e41a0a5f568d
-- title:
--   Orb Bound FW: base shift add nsmul
-- statement:
--   The Orb Bound FW construction uses the base shift add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L18-L21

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

theorem PI.OrbBoundFW.base_shift_add_nsmul (X : Inst D L) (h t : HH D) (m : ℕ) : X.bs h (t + m • h) = X.bs h t := by sorry
