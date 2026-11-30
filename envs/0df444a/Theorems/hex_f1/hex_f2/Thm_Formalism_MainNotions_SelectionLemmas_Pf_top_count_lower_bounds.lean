-- Prove2me | Theorems.hex_f1.hex_f2.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_count_lower_bounds
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.top_count_lower_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:53:39.067962+00:00
-- url     : https://prove2.me/theorems/f1f25b95-57a2-5133-87ea-0027781c5ed0
-- title:
--   Pf: top count lower bounds
-- statement:
--   The Pf construction uses the top count lower bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroModUniformiser.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroModUniformiser.lean#L25-L25

import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Definitions.hex_ff.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WordOrderBoundOfNumericBound
import Definitions.hex_5e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LateVectorsDistinctTops
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.top_count_lower_bounds (C₀ : ℝ) (hC : 32 ≤ C₀) : TopCountLowerBounds C₀ := by sorry
