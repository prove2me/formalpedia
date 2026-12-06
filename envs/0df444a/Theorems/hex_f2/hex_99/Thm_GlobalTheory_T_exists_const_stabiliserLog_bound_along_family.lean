-- Prove2me | Theorems.hex_f2.hex_99.Thm_GlobalTheory_T_exists_const_stabiliserLog_bound_along_family
-- name    : GlobalTheory.T.exists_const_stabiliserLog_bound_along_family
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:30:38.876253+00:00
-- url     : https://prove2.me/theorems/f29992c6-93dd-5f03-b90c-99b8c33d58df
-- title:
--   T: exists const stabiliser Log bound along family
-- statement:
--   The T construction uses the exists const stabiliser Log bound along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ba.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyA
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_const_stabiliserLog_bound_along_family : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) C := by sorry
