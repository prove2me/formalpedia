-- Prove2me | Theorems.hex_ea.hex_ee.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2sk
-- name    : Formalism.L2.LinkedFamiliesFixedSide.c2sk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:55:41.285196+00:00
-- url     : https://prove2.me/theorems/eaee470d-37ff-5837-bb40-7e7e4a85acdb
-- title:
--   Linked Families Fixed Side: c2sk
-- statement:
--   The Linked Families Fixed Side construction uses the c2sk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSR.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSR.lean#L12-L14

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2

theorem Formalism.L2.LinkedFamiliesFixedSide.c2sk {eps : ℝ} {Fm : FamP eps} (h : LinkedFamiliesFixedSide Fm) : LinkedFamiliesKernelFrame Fm := by sorry
