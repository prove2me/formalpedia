-- Prove2me | Theorems.hex_fe.hex_8f.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_upper_bound
-- name    : Formalism.MainNotions.G.symbolGeneratorData.letter_enum_upper_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:08.048026+00:00
-- url     : https://prove2.me/theorems/fe8fe04b-102e-57f7-a5c6-e01ff403fc15
-- title:
--   symbol Generator Data: letter enum upper bound
-- statement:
--   The symbol Generator Data construction uses the letter enum upper bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L98-L99

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.letter_enum_upper_bound (i : Fin (Mj F j)) : eL F j i ≤ F.fr j (r - 1) := by sorry
