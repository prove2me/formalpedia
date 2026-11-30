-- Prove2me | Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:18:36.693803+00:00
-- url     : https://prove2.me/theorems/f2dde668-f4fc-4f0a-ae60-734626c48dfc
-- title:
--   Algebraic Valuation Trichotomy: algebra Map mk O
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the algebra Map mk O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L15-L16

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO (x y : ℤ) :
    algebraMap (𝓞 (Kq m)) (Kq m) (mkO m x y) = ⟨x, y⟩ := by sorry

attribute [defeq] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
