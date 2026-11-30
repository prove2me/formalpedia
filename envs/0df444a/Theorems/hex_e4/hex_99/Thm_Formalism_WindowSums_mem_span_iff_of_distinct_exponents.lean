-- Prove2me | Theorems.hex_e4.hex_99.Thm_Formalism_WindowSums_mem_span_iff_of_distinct_exponents
-- name    : Formalism.WindowSums.mem_span_iff_of_distinct_exponents
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:42.772856+00:00
-- url     : https://prove2.me/theorems/e499e766-9c2a-479d-b679-0be2bf578d51
-- title:
--   Window Sums: mem span iff of distinct exponents
-- statement:
--   The Window Sums construction uses the mem span iff of distinct exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/DistinctTerms.lean#L9-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/DistinctTerms.lean#L9-L82

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_19.hex_31.Def_Formalism_WindowSums_AnnihilatorPolynomials_DistinctTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries

theorem Formalism.WindowSums.mem_span_iff_of_distinct_exponents : DistinctTerms := by sorry
