-- Prove2me | Theorems.hex_f5.hex_8d.Thm_GlobalTheory_T_hermitian_norm_triangle_inequality
-- name    : GlobalTheory.T.hermitian_norm_triangle_inequality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:27:26.844126+00:00
-- url     : https://prove2.me/theorems/f58dc0bf-b992-4952-a0c1-356d9d2d1e03
-- title:
--   T: hermitian norm triangle inequality
-- statement:
--   The T construction uses the hermitian norm triangle inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianNormTriangleInequalityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianNormTriangleInequalityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_82.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequality
import Mathlib
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_norm_triangle_inequality : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ), Hm.PosDef → √(((a + b) ⬝ᵥ Hm.mulVec (star (a + b))).re) ≤ √((a ⬝ᵥ Hm.mulVec (star a)).re) + √((b ⬝ᵥ Hm.mulVec (star b)).re) := by sorry
