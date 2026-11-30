-- Prove2me | Theorems.hex_dc.hex_ef.Thm_UpperTheory_V_conductor_bounds_of_isChiField
-- name    : UpperTheory.V.conductor_bounds_of_isChiField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:30:58.544736+00:00
-- url     : https://prove2.me/theorems/dcef830e-4c46-4b30-bfc3-ae189586598c
-- title:
--   V: conductor bounds of is Chi Field
-- statement:
--   The V construction uses the conductor bounds of is Chi Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/ConductorBoundsOfIsChiField.lean#L77-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/ConductorBoundsOfIsChiField.lean#L77-L119

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_0e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ConductorBoundsOfIsChiField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.conductor_bounds_of_isChiField :
    ∀ (ψ : PChar) (e q d : ℕ), 0 < q → 0 < d → ∀ (E : Type) [Field E] [NumberField E], IsChiField ψ e q d E →
      1 ≤ condF E ∧ condF E ≤ 2 ^ (e + 2) * ψ.N * q * d ∧ Module.finrank ℚ E ≤ condF E := by sorry
