-- Prove2me | Theorems.hex_f9.hex_81.Thm_Formalism_MainNotions_Proposition5Numerics_dg_mem_LL
-- name    : Formalism.MainNotions.Proposition5Numerics.dg_mem_LL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:43:21.627078+00:00
-- url     : https://prove2.me/theorems/f9814b0b-03de-58bc-90e2-4242c42f234b
-- title:
--   Proposition5 Numerics: dg mem LL
-- statement:
--   The Proposition5 Numerics construction uses the dg mem LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L83-L84

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}

theorem Formalism.MainNotions.Proposition5Numerics.dg_mem_LL {j t : ℤ} : t ∈ Fr.LLset j ↔ (Fr.fr (j - 1) (r - 1) < t ∧ t < Fr.fr j 0) ∧ posOf n' t ∈ Fr.TT := by sorry
