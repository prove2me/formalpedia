-- Prove2me | Theorems.hex_dc.hex_ca.Thm_GlobalTheory_GamMul_PutNest_stdSum_symm_ge
-- name    : GlobalTheory.GamMul.PutNest.stdSum_symm_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:33.789785+00:00
-- url     : https://prove2.me/theorems/dcca6c05-0868-53d0-baaa-a3998c17f965
-- title:
--   Put Nest: std Sum symm ge
-- statement:
--   The Put Nest construction uses the std Sum symm ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L15-L17

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.PutNest

theorem GlobalTheory.GamMul.PutNest.stdSum_symm_ge {p₁ p₂ p : ℕ} (h : p₁ + p₂ = p) (r : Fin p) (hr : p₁ ≤ r.val) :
    (stdSum h).symm r = Sum.inr ⟨r.val - p₁, by omega⟩ := by sorry
