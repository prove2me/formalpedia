-- Prove2me | Theorems.hex_ff.hex_2d.Thm_Formalism_IndefR_Mult_sum_first
-- name    : Formalism.IndefR.Mult.sum_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:49.344272+00:00
-- url     : https://prove2.me/theorems/ff2de05a-1ae8-5dd5-829e-7db1ccd845a4
-- title:
--   Mult: sum first
-- statement:
--   The Mult construction uses the sum first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L61-L65

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.sum_first (p q : ℕ) : ∑ i ∈ Finset.range (p + q), (if i < p then 1 else 0) = p := by sorry
