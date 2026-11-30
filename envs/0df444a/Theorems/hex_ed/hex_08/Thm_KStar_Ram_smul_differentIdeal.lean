-- Prove2me | Theorems.hex_ed.hex_08.Thm_KStar_Ram_smul_differentIdeal
-- name    : KStar.Ram.smul_differentIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:12.811819+00:00
-- url     : https://prove2.me/theorems/ed08bd60-a1c6-5760-80bd-4041815a78b7
-- title:
--   Ram: smul different Ideal
-- statement:
--   The Ram construction uses the smul different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/FieldDisc.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/FieldDisc.lean#L43-L50

import Definitions.hex_d9.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDefs
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_FieldDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open NumberField
open scoped Pointwise
variable (E : Type*) [Field E] [NumberField E]

theorem KStar.Ram.smul_differentIdeal (σ : Gal(E/ℚ)) :
    σ • differentIdeal ℤ (𝓞 E) = differentIdeal ℤ (𝓞 E) := by sorry
