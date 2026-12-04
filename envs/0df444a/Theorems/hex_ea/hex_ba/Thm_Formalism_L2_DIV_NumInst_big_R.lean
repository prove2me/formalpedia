-- Prove2me | Theorems.hex_ea.hex_ba.Thm_Formalism_L2_DIV_NumInst_big_R
-- name    : Formalism.L2.DIV.NumInst.big_R
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:59.070598+00:00
-- url     : https://prove2.me/theorems/eabaa096-9381-5d87-b613-adeaa049f050
-- title:
--   Num Inst: big R
-- statement:
--   The Num Inst construction uses the big R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L816-L816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L816-L816

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.L2.DIV.NumInst
open Formalism.BasicNotions.Examples₂

theorem Formalism.L2.DIV.NumInst.big_R : numBig.R = R0 := by sorry
