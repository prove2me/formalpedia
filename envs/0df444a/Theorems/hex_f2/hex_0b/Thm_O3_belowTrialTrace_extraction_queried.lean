-- Prove2me | Theorems.hex_f2.hex_0b.Thm_O3_belowTrialTrace_extraction_queried
-- name    : O3.belowTrialTrace_extraction_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:54.385221+00:00
-- url     : https://prove2.me/theorems/f20b30cd-2ca5-439a-9190-2147ada01cc8
-- title:
--   O3: below Trial Trace extraction queried
-- statement:
--   The O3 construction uses the below Trial Trace extraction queried property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L257-L263
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L257-L263

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowTrialTrace_extraction_queried {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) (extraction : Vec d) :
    extraction ∈
      (belowTrialTrace oracle y accelerated extraction).map Observation.point := by sorry
