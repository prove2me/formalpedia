-- Prove2me | Theorems.hex_f0.hex_ce.Thm_GlobalTheory_T_isCompact_GL_of_compact_invertibleMatrices
-- name    : GlobalTheory.T.isCompact_GL_of_compact_invertibleMatrices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:20.576133+00:00
-- url     : https://prove2.me/theorems/f0cefd0c-3a4a-5201-8115-6c6634dac50a
-- title:
--   T: is Compact GL of compact invertible Matrices
-- statement:
--   The T construction uses the is Compact GL of compact invertible Matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactGLOfCompactInvertibleMatricesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactGLOfCompactInvertibleMatricesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatrices
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_e6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatricesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_GL_of_compact_invertibleMatrices : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (T : Set (Lie E n)), IsCompact T → T ⊆ invSet E n → IsCompact {y : GL (Fin n) (Cinf E) | toL (y : Matrix (Fin n) (Fin n) (Cinf E)) ∈ T} := by sorry
