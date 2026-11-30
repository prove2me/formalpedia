-- Prove2me | Theorems.hex_de.hex_da.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_X
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:59.813212+00:00
-- url     : https://prove2.me/theorems/deda9c1d-1937-5725-8cf4-e19b0a64c0a6
-- title:
--   Lemma BAlt: gl action X
-- statement:
--   The Lemma BAlt construction uses the gl action X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L658-L670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L658-L670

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_X (a b : Fin n) (l : Fin N) (m : Fin n) :
    glAct R LL Set.univ a b (X (l, m)) =
      if LL.vec l then (if m = b then X (l, a) else 0) else (if m = a then -X (l, b) else 0) := by sorry
