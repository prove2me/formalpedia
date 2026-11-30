-- Prove2me | Theorems.hex_ea.hex_f1.Thm_GlobalTheory_GamMul_PutNest_part1
-- name    : GlobalTheory.GamMul.PutNest.part1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:28.629753+00:00
-- url     : https://prove2.me/theorems/eaf1132c-728c-5ced-a7c9-57494b0c04f6
-- title:
--   Put Nest: part1
-- statement:
--   The Put Nest construction uses the part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdSumSymmLt.lean#L19-L29

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1
import Theorems.hex_4e.hex_a4.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_part1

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

theorem GlobalTheory.GamMul.PutNest.part1 {R : Type} [CommRing R] (n m o o' o₁ o₂ p q : ℕ) (X : Matrix (Fin p) (Fin q) R)
    (h1 : o₁ + p ≤ m) (h2 : o₂ + q ≤ m) : put n o o' (put m o₁ o₂ X) = put n (o + o₁) (o' + o₂) X := by sorry
