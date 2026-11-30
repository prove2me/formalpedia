-- Prove2me | Theorems.hex_e1.hex_e0.Thm_PI_UnitKronW_posDef_form_ne_zero
-- name    : PI.UnitKronW.posDef_form_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:30:20.984002+00:00
-- url     : https://prove2.me/theorems/e1e0c206-d3ca-4b04-8c5c-b778266ca5a8
-- title:
--   Unit Kron W: pos Def form ne zero
-- statement:
--   The Unit Kron W construction uses the pos Def form ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitKronecker/PosDefFormNeZero.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitKronecker/PosDefFormNeZero.lean#L14-L16

import Mathlib
import Definitions.hex_7a.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_Development
import Definitions.hex_a3.hex_00.Def_Lemmata_GeneralBFactRightBis_Imports
import Definitions.hex_76.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitKronecker_PosDefFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitKronW
open Matrix Polynomial ComplexOrder

theorem PI.UnitKronW.posDef_form_ne_zero {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {v : Fin k → ℂ}
    (hv : v ≠ 0) : star v ⬝ᵥ (H *ᵥ v) ≠ 0 := by sorry
