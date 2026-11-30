-- Prove2me | Theorems.hex_f8.hex_c3.Thm_PI_TwChrOne_Pf_int_of_mem_stdAt
-- name    : PI.TwChrOne.Pf.int_of_mem_stdAt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:17:33.011832+00:00
-- url     : https://prove2.me/theorems/f8c3e5ee-44fa-4279-8edc-06a4510bd573
-- title:
--   Pf: int of mem std At
-- statement:
--   The Pf construction uses the int of mem std At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedCharacterOne/IsIntegralAtSuperdiagonalSum.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedCharacterOne/IsIntegralAtSuperdiagonalSum.lean#L124-L127

import Definitions.hex_12.hex_d7.Def_Formalism_PeriodIntegrals_TwChrOne
import Definitions.hex_c2.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_IsIntegralAtSuperdiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwChrOne PI.TwChrOne.Pf
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {n : ℕ}

theorem PI.TwChrOne.Pf.int_of_mem_stdAt {x : Sp E n} (hx : x ∈ stdAt E n P) (i : Fin n) : IntAt P (x i) := by sorry
