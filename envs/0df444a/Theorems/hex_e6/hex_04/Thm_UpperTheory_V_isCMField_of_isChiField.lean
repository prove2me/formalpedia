-- Prove2me | Theorems.hex_e6.hex_04.Thm_UpperTheory_V_isCMField_of_isChiField
-- name    : UpperTheory.V.isCMField_of_isChiField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:57.709337+00:00
-- url     : https://prove2.me/theorems/e6044abc-6e9b-5a4c-bf14-f2e13de0ce90
-- title:
--   V: is CMField of is Chi Field
-- statement:
--   The V construction uses the is CMField of is Chi Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/IsCMFieldOfIsChiField.lean#L7-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/IsCMFieldOfIsChiField.lean#L7-L60

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot
import Definitions.hex_29.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_IsCMFieldOfIsChiField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.isCMField_of_isChiField :
    ∀ (ψ : PChar) (e q d : ℕ), q.Prime → q % 4 = 3 → ∀ (E : Type) [Field E] [NumberField E], IsChiField ψ e q d E → IsCMField E := by sorry
