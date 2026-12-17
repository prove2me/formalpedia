-- Prove2me | Theorems.hex_e3.hex_1c.Thm_GlobalTheory_HodgeLocGeo_Pointwise_log_prod_rpow_neg
-- name    : GlobalTheory.HodgeLocGeo.Pointwise.log_prod_rpow_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:03:46.414541+00:00
-- url     : https://prove2.me/theorems/e31c3a36-58aa-5641-b9e0-85edb962c78e
-- title:
--   Pointwise: log prod rpow neg
-- statement:
--   The Pointwise construction uses the log prod rpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L15-L19

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.Pointwise

theorem GlobalTheory.HodgeLocGeo.Pointwise.log_prod_rpow_neg {κ : Type} [Fintype κ] (x l : κ → ℝ) (hx : ∀ i, 0 < x i) :
    Real.log (∏ i, x i ^ (-l i)) = -∑ i, l i * Real.log (x i) := by sorry
