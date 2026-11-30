-- Prove2me | Theorems.hex_e7.hex_9e.Thm_GlobalTheory_FinGL_RootExchange_chi_mul
-- name    : GlobalTheory.FinGL.RootExchange.chi_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:52.566233+00:00
-- url     : https://prove2.me/theorems/e79ea19a-73e2-51b5-b63a-ca5b112d7184
-- title:
--   Root Exchange: chi mul
-- statement:
--   The Root Exchange construction uses the chi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L250-L255

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.RootExchange.chi_mul (ψ : AddChar F ℂ) (ρ k : ℕ) {x y : GL (Fin r) F} (hx : x ∈ unipSym F r ρ k)
    (hy : y ∈ unipSym F r ρ k) :
    ψ (edgeSum (symEdge ρ k) (x * y)) = ψ (edgeSum (symEdge ρ k) x) * ψ (edgeSum (symEdge ρ k) y) := by sorry
