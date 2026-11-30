-- Prove2me | Theorems.hex_db.hex_6f.Thm_Formalism_BasicNotions_D7_one_lt_cond
-- name    : Formalism.BasicNotions.D7.one_lt_cond
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:39.562122+00:00
-- url     : https://prove2.me/theorems/db6fdd1e-8714-57d0-80cf-df1a2fc7e4fe
-- title:
--   D7: one lt cond
-- statement:
--   The D7 construction uses the one lt cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L80-L85

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)

theorem Formalism.BasicNotions.D7.one_lt_cond : 1 < D.host.QS * D.host.q * D.host.d := by sorry
