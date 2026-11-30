-- Prove2me | Theorems.hex_e0.hex_ab.Thm_GlobalTheory_T_adelicMatrixDegree_le_two_mul_of_upperTriangular
-- name    : GlobalTheory.T.adelicMatrixDegree_le_two_mul_of_upperTriangular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:20:40.346164+00:00
-- url     : https://prove2.me/theorems/e0abf77c-2af4-580f-8be6-d6f20f6608ef
-- title:
--   T: adelic Matrix Degree le two mul of upper Triangular
-- statement:
--   The T construction uses the adelic Matrix Degree le two mul of upper Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement.lean#L10-L12

import Mathlib
import Definitions.hex_c8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangular
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicMatrixDegree_le_two_mul_of_upperTriangular : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∀ (g : Place k F → Matrix (Fin 2) (Fin 2) F), admitted g → (∀ v, g v 1 0 = 0) → ∀ b : ℝ, LinesLE g b → (deg g : ℝ) ≤ 2 * b := by sorry
