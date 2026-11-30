-- Prove2me | Theorems.hex_dd.hex_33.Thm_Formalism_MainNotions_WachCoordinates_vPP1_le_kapPar
-- name    : Formalism.MainNotions.WachCoordinates.vPP1_le_kapPar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:00:25.263852+00:00
-- url     : https://prove2.me/theorems/dd3385e1-df2f-4aab-a703-dbc368e5b18d
-- title:
--   Wach Coordinates: v PP1 le kap Par
-- statement:
--   The Wach Coordinates construction uses the v PP1 le kap Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L124-L129

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.vPP1_le_kapPar (l g h ell : ℕ) {w₁ w₂ w₃ : Finset ℤ} (h₁ : w₁ ∈ wins g h)
    (h₂ : w₂ ∈ wins g h) (h₃ : w₃ ∈ wins g h) :
    vPP1 l ell (w₁ ∪ w₂ ∪ w₃) ≤ kapPar l g h ell := by sorry
