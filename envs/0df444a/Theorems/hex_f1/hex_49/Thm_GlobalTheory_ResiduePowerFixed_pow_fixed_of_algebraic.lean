-- Prove2me | Theorems.hex_f1.hex_49.Thm_GlobalTheory_ResiduePowerFixed_pow_fixed_of_algebraic
-- name    : GlobalTheory.ResiduePowerFixed.pow_fixed_of_algebraic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:03.258466+00:00
-- url     : https://prove2.me/theorems/f149e8b9-387b-50f5-af54-e30a01330b70
-- title:
--   Residue Power Fixed: pow fixed of algebraic
-- statement:
--   The Residue Power Fixed construction uses the pow fixed of algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowFixedOfAlgebraic.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowFixedOfAlgebraic.lean#L7-L19

import Mathlib
import Definitions.hex_fc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowFixedOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.ResiduePowerFixed

theorem GlobalTheory.ResiduePowerFixed.pow_fixed_of_algebraic (l : ℕ) [Fact (Nat.Prime l)] {k : Type} [Field k]
    [Algebra (ZMod l) k] (y : k) (hy : IsAlgebraic (ZMod l) y) :
    ∃ N : ℕ, 0 < N ∧ y ^ l ^ N = y := by sorry
