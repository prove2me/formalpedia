-- Prove2me | Theorems.hex_f8.hex_7f.Thm_GlobalTheory_JR_UnitChar_isCompact_bdd
-- name    : GlobalTheory.JR.UnitChar.isCompact_bdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:16.691043+00:00
-- url     : https://prove2.me/theorems/f87f18b1-a6f3-5166-af22-81773eb1f1f1
-- title:
--   Unit Char: is Compact bdd
-- statement:
--   The Unit Char construction uses the is Compact bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L211-L223

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]

theorem GlobalTheory.JR.UnitChar.isCompact_bdd (r : ℕ) [ContinuousStar E] [ProperSpace E] (B : ℝ) :
    IsCompact {h : unitaryGroup (Fin r) E | ∀ i j, ‖(h : Matrix (Fin r) (Fin r) E) i j‖ ≤ B} := by sorry
