-- Prove2me | Theorems.hex_e8.hex_95.Thm_GlobalTheory_HodgeLocGeo_Pointwise_rootNorm_castAdd
-- name    : GlobalTheory.HodgeLocGeo.Pointwise.rootNorm_castAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:24:37.189329+00:00
-- url     : https://prove2.me/theorems/e895bb70-f6cc-57bb-9bb8-e3094fd19d8d
-- title:
--   Pointwise: root Norm cast Add
-- statement:
--   The Pointwise construction uses the root Norm cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L21-L28

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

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

theorem GlobalTheory.HodgeLocGeo.Pointwise.rootNorm_castAdd {N j : ℕ} (hpq : j + (N - j) = N) (cW cΩ : ℝ)
    (GW : Matrix (Fin j) (Fin j) ℂ) (GΩ : Matrix (Fin (N - j)) (Fin (N - j)) ℂ)
    (Z : Matrix (Fin j) (Fin (N - j)) ℂ) (i : Fin j) :
    rootNorm N j cW cΩ GW GΩ Z (Fin.cast hpq (Fin.castAdd (N - j) i)) =
      GlobalTheory.GradedNorm.grSq (wLine cW GW Z) i := by sorry
