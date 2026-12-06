-- Prove2me | Theorems.hex_dc.hex_66.Thm_GlobalTheory_T_exists_pos_integral_halfAdelicMatrix_leftMul_eq
-- name    : GlobalTheory.T.exists_pos_integral_halfAdelicMatrix_leftMul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:04:21.390626+00:00
-- url     : https://prove2.me/theorems/dc66c6f0-9b73-524a-8f43-f0ce6a2de370
-- title:
--   T: exists pos integral half Adelic Matrix left Mul eq
-- statement:
--   The T construction uses the exists pos integral half Adelic Matrix left Mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_99.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPosIntegralHalfAdelicMatrixLeftMulEq
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pos_integral_halfAdelicMatrix_leftMul_eq : ∀ (D : D7) (a : AE D) (m n : ℕ) (M M' : Matrix (Fin m) (Fin m) (AE D)), M * M' = 1 → M' * M = 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ φ : halfMx a m n → ℂ, ∫ t, φ (leftMul a M t) ∂haarHalf a m n = κ * ∫ t, φ t ∂haarHalf a m n := by sorry
