-- Prove2me | Theorems.hex_f9.hex_fe.Thm_GlobalTheory_EdgeUnr_val_lt_one_iff
-- name    : GlobalTheory.EdgeUnr.val_lt_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:23.84214+00:00
-- url     : https://prove2.me/theorems/f9febb0f-5467-5e59-9f96-89b3bc6c3795
-- title:
--   Edge Unr: val lt one iff
-- statement:
--   The Edge Unr construction uses the val lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeEqZeroOfInert.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeEqZeroOfInert.lean#L10-L18

import Mathlib
import Definitions.hex_00.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CobOn
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeEqZeroOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KEdge GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.EdgeUnr
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.EdgeUnr.val_lt_one_iff (B : ValuationSubring Ω) (z : Ω) : B.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ B := by sorry
