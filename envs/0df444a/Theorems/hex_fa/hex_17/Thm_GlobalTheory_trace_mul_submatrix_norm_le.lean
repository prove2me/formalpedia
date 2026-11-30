-- Prove2me | Theorems.hex_fa.hex_17.Thm_GlobalTheory_trace_mul_submatrix_norm_le
-- name    : GlobalTheory.trace_mul_submatrix_norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:44.3004+00:00
-- url     : https://prove2.me/theorems/fa17b41c-db72-5521-bf48-80f110217fcc
-- title:
--   Global Theory: trace mul submatrix norm le
-- statement:
--   The Global Theory construction uses the trace mul submatrix norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceProductSubmatrixNormBound.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceProductSubmatrixNormBound.lean#L8-L42

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_28.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory

theorem GlobalTheory.trace_mul_submatrix_norm_le {m : ℕ} (k : Fin (m + 1)) (P : Matrix (Fin k) (Fin k) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (b g : ℝ) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hP : ∀ y, ‖P *ᵥ y‖ ≤ b * ‖y‖) (hX : ∀ x, ‖X *ᵥ x‖ ≤ g * ‖x‖) :
    ‖(P * X.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
      (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace‖ ≤ m * (b * g) := by sorry
