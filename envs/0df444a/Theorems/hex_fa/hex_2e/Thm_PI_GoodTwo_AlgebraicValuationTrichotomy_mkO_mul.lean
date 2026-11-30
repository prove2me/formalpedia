-- Prove2me | Theorems.hex_fa.hex_2e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_mul
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:29:08.902726+00:00
-- url     : https://prove2.me/theorems/fa2ea1e7-2433-4f0a-a970-d365508b4b5d
-- title:
--   Algebraic Valuation Trichotomy: mk O mul
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the mk O mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L24-L28

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_mul (a b c e : ℤ) :
    mkO m a b * mkO m c e = mkO m (a * c - m * b * e) (a * e + b * c + b * e) := by sorry
