-- Prove2me | Theorems.hex_e0.hex_42.Thm_GlobalTheory_TriFrame_gl_invariant
-- name    : GlobalTheory.TriFrame.gl_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:40:37.026685+00:00
-- url     : https://prove2.me/theorems/e0423746-b9c7-5c36-96f3-bb0c6d0def13
-- title:
--   Tri Frame: gl invariant
-- statement:
--   The Tri Frame construction uses the gl invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodular.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodular.lean#L42-L44

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TriFrame
open GlobalTheory GlobalTheory.TriFrame

theorem GlobalTheory.TriFrame.gl_invariant : ∀ {C : Type} [NormedField C] [IsUltrametricDist C] {r : ℕ} (Q Q' N : Matrix (Fin r) (Fin r) C),
    Q' * Q = 1 → (∀ l k, ‖Q l k‖ ≤ 1) → (∀ l k, ‖Q' l k‖ ≤ 1) → ∀ i, matNorm (Q * N) i = matNorm N i := by sorry
