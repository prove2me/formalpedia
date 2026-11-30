-- Prove2me | Theorems.hex_f6.hex_04.Thm_KStar_Choice_rootDeg_dvd
-- name    : KStar.Choice.rootDeg_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:41.928772+00:00
-- url     : https://prove2.me/theorems/f6044ef2-dc2e-5ef7-ba3f-d1355bb86670
-- title:
--   Choice: root Deg dvd
-- statement:
--   The Choice construction uses the root Deg dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L33-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/NCField.lean#L33-L73

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open KStar KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}

theorem KStar.Choice.rootDeg_dvd (hl : l.Prime) :
    rootDeg E l ∣ l - 1 ∧ (rootDeg E l = 1 ↔ 0 < rootNu E l) := by sorry
