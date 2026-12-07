-- Prove2me | Theorems.hex_fb.hex_dd.Thm_GlobalTheory_LocFub_headL_apply
-- name    : GlobalTheory.LocFub.headL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:29.51721+00:00
-- url     : https://prove2.me/theorems/fbdd317d-d5c4-5781-806a-049c2c319061
-- title:
--   Loc Fub: head L apply
-- statement:
--   The Loc Fub construction uses the head L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLApply.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLApply.lean#L23-L23

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.LocFub
open GlobalTheory.CxForm

theorem GlobalTheory.LocFub.headL_apply {n : ℕ} (v : V (n + 1)) (a : Fin n) : headL n v a = v (Fin.castSucc a) := by sorry
