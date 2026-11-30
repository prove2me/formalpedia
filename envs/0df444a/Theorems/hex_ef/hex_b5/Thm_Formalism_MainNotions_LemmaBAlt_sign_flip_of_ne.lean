-- Prove2me | Theorems.hex_ef.hex_b5.Thm_Formalism_MainNotions_LemmaBAlt_sign_flip_of_ne
-- name    : Formalism.MainNotions.LemmaBAlt.sign_flip_of_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:52:48.071398+00:00
-- url     : https://prove2.me/theorems/efb5325f-70ef-46b3-8d9a-0e9680e34483
-- title:
--   Lemma BAlt: sign flip of ne
-- statement:
--   The Lemma BAlt construction uses the sign flip of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L495-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L495-L498

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.sign_flip_of_ne {a b : Fin n} (hab : a ≠ b) : (if b < a then (-1 : P) else 1) = -(if a < b then (-1 : P) else 1) := by sorry
