-- Prove2me | Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
-- name    : Formalism.BasicNotions.Host.conj_sqrtMinusD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:43:03.339583+00:00
-- url     : https://prove2.me/theorems/fee94c67-7f69-5005-81f5-79ae6f1b7bfd
-- title:
--   Host: conj sqrt Minus D
-- statement:
--   The Host construction uses the conj sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ConjSqrtMinusD.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ConjSqrtMinusD.lean#L13-L29

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open NumberField
variable {R : Ranks}

theorem Formalism.BasicNotions.Host.conj_sqrtMinusD (H : Host R) : H.conj H.sqrtMinusD = -H.sqrtMinusD := by sorry
