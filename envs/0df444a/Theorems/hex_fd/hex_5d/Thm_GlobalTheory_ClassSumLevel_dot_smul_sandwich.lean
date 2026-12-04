-- Prove2me | Theorems.hex_fd.hex_5d.Thm_GlobalTheory_ClassSumLevel_dot_smul_sandwich
-- name    : GlobalTheory.ClassSumLevel.dot_smul_sandwich
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:01:34.759271+00:00
-- url     : https://prove2.me/theorems/fd5debb2-16bc-5fbc-bd5b-a1be31fd69a1
-- title:
--   Class Sum Level: dot smul sandwich
-- statement:
--   The Class Sum Level construction uses the dot smul sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumLeFrameNormSqGoodPart.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumLeFrameNormSqGoodPart.lean#L25-L28

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartLevelFormInfinitePlaceEqClassSumStatement
import Definitions.hex_b0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEqStatement
import Definitions.hex_f9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlaceStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumPrincipalLevelEqCardMulClassSumStatement
import Definitions.hex_70.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder

theorem GlobalTheory.ClassSumLevel.dot_smul_sandwich {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (M : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (x : Fin n → ℂ) : star x ⬝ᵥ ((c • (A.conjTranspose * M * A)) *ᵥ x) = c * (star (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x))) := by sorry
