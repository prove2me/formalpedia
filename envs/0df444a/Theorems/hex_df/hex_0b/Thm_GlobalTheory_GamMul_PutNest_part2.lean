-- Prove2me | Theorems.hex_df.hex_0b.Thm_GlobalTheory_GamMul_PutNest_part2
-- name    : GlobalTheory.GamMul.PutNest.part2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:32.787128+00:00
-- url     : https://prove2.me/theorems/df0b530c-f66c-55fc-bc26-afaa05c24590
-- title:
--   Put Nest: part2
-- statement:
--   The Put Nest construction uses the part2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L31-L45

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6e.hex_fc.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_part2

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

theorem GlobalTheory.GamMul.PutNest.part2 {R : Type} [CommRing R] (n o₁ o₂ p q p₁ p₂ : ℕ) (h : p₁ + p₂ = p) (X : Matrix (Fin p₁) (Fin q) R)
    (Y : Matrix (Fin p₂) (Fin q) R) :
    put n o₁ o₂ ((fromRows X Y).submatrix (stdSum h).symm id) = put n o₁ o₂ X + put n (o₁ + p₁) o₂ Y := by sorry
