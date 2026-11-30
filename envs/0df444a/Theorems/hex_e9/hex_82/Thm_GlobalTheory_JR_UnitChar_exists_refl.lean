-- Prove2me | Theorems.hex_e9.hex_82.Thm_GlobalTheory_JR_UnitChar_exists_refl
-- name    : GlobalTheory.JR.UnitChar.exists_refl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:21.605933+00:00
-- url     : https://prove2.me/theorems/e98265ab-8a51-5fdf-9d9d-09df67d95299
-- title:
--   Unit Char: exists refl
-- statement:
--   The Unit Char construction uses the exists refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L129-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L129-L155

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

theorem GlobalTheory.JR.UnitChar.exists_refl [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖)
    (g : unitaryGroup (Fin r) E) (k : Fin r)
    (hg : ∀ i : Fin r, k < i → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1)
    (hk : (g : Matrix (Fin r) (Fin r) E) k k ≠ 1) :
    ∃ R : unitaryGroup (Fin r) E, BddPow R ∧
      ∀ i : Fin r, k ≤ i → col ((R * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i = Pi.single i 1 := by sorry
