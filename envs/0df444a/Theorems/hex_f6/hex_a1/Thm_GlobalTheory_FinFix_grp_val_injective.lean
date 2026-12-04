-- Prove2me | Theorems.hex_f6.hex_a1.Thm_GlobalTheory_FinFix_grp_val_injective
-- name    : GlobalTheory.FinFix.grp_val_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:30:27.958371+00:00
-- url     : https://prove2.me/theorems/f6a19037-e459-5f6a-81de-6220e1aaa0bc
-- title:
--   Fin Fix: grp val injective
-- statement:
--   The Fin Fix construction uses the grp val injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntOfDenLe.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntOfDenLe.lean#L37-L50

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedImageInFinitelyGeneratedSubgroupStatement
import Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsRealIndependent
import Definitions.hex_55.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorSquaredBound
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominatorsStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicDenominatorBound
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FinFix
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinFix.grp_val_injective (G : HTGroup p) (β : G.Cˣ) :
    Function.Injective (fun y : grp G β => (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) := by sorry
