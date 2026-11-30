-- Prove2me | Theorems.hex_e6.hex_a0.Thm_GlobalTheory_JR_UnitChar_exists_sign
-- name    : GlobalTheory.JR.UnitChar.exists_sign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:22.705245+00:00
-- url     : https://prove2.me/theorems/e6a07f1f-51a2-5ee7-8ea7-f3db5bc3d8b8
-- title:
--   Unit Char: exists sign
-- statement:
--   The Unit Char construction uses the exists sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L103-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L103-L127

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
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]

theorem GlobalTheory.JR.UnitChar.exists_sign [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (h2 : (2 : E) ≠ 0)
    (g : unitaryGroup (Fin r) E) (k : Fin r)
    (hg : ∀ i : Fin r, k < i → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) :
    ∃ D : unitaryGroup (Fin r) E, BddPow D ∧
      (∀ i : Fin r, k < i → col ((D * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) ∧
      ((D * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) k k ≠ 1 := by sorry
