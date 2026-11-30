-- Prove2me | Theorems.hex_f1.hex_e0.Thm_GlobalTheory_trace_eq_of_intertwined_by_quasi_inverse
-- name    : GlobalTheory.trace_eq_of_intertwined_by_quasi_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:49.389389+00:00
-- url     : https://prove2.me/theorems/f1e0c720-2660-49fa-8b89-1e6083106100
-- title:
--   Global Theory: trace eq of intertwined by quasi inverse
-- statement:
--   The Global Theory construction uses the trace eq of intertwined by quasi inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixSandwichTraceEq.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixSandwichTraceEq.lean#L7-L48

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.trace_eq_of_intertwined_by_quasi_inverse (A : Type) [CommRing A] [IsDomain A] (h : ℕ) (μ : A)
    (F G X Y : Matrix (Fin h) (Fin h) A) (hμ : μ ≠ 0)
    (hGF : G * F = μ • (1 : Matrix (Fin h) (Fin h) A)) (hFX : F * X = Y * F) :
    F * G = μ • (1 : Matrix (Fin h) (Fin h) A) ∧ X * G = G * Y ∧ Y.trace = X.trace := by sorry
