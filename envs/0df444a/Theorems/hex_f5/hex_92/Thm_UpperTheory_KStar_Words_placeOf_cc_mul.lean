-- Prove2me | Theorems.hex_f5.hex_92.Thm_UpperTheory_KStar_Words_placeOf_cc_mul
-- name    : UpperTheory.KStar.Words.placeOf_cc_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:09:52.08205+00:00
-- url     : https://prove2.me/theorems/f592156d-3f97-539b-bc4b-8d940fc89aba
-- title:
--   Words: place Of cc mul
-- statement:
--   The Words construction uses the place Of cc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L32-L39

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}

theorem UpperTheory.KStar.Words.placeOf_cc_mul (g : φ.GG) : Frame.placeOf (φ.cc * g) = Frame.placeOf g := by sorry
