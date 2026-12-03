-- Prove2me | Theorems.hex_fa.hex_9f.Thm_Formalism_MainNotions_Gaps_LevGap_diagLat_span
-- name    : Formalism.MainNotions.Gaps.LevGap.diagLat_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:41:22.696568+00:00
-- url     : https://prove2.me/theorems/fa9f5609-375d-5fe5-975d-caf5d60eef10
-- title:
--   Lev Gap: diag Lat span
-- statement:
--   The Lev Gap construction uses the diag Lat span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L72-L79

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

theorem Formalism.MainNotions.Gaps.LevGap.diagLat_span {a : n → E} (ha : ∀ i, a i ≠ 0) :
    Submodule.span E (diagLat a : Set (n → E)) = ⊤ := by sorry
