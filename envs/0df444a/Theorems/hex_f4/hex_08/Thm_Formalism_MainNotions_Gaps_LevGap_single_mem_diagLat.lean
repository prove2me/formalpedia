-- Prove2me | Theorems.hex_f4.hex_08.Thm_Formalism_MainNotions_Gaps_LevGap_single_mem_diagLat
-- name    : Formalism.MainNotions.Gaps.LevGap.single_mem_diagLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:41:00.498043+00:00
-- url     : https://prove2.me/theorems/f4086bbb-b24e-5c3e-9b90-0751807ff079
-- title:
--   Lev Gap: single mem diag Lat
-- statement:
--   The Lev Gap construction uses the single mem diag Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L44-L49

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LevGap.single_mem_diagLat (a : n → E) (i : n) : Pi.single i (a i) ∈ diagLat a := by sorry
