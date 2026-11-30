-- Prove2me | Theorems.hex_ff.hex_40.Thm_GlobalTheory_T_exists_homogeneousPolyCocycle_eqOn_congruence
-- name    : GlobalTheory.T.exists_homogeneousPolyCocycle_eqOn_congruence
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:50:38.091951+00:00
-- url     : https://prove2.me/theorems/ff40ec67-369d-5287-aed7-a8540eba6440
-- title:
--   T: exists homogeneous Poly Cocycle eq On congruence
-- statement:
--   The T construction uses the exists homogeneous Poly Cocycle eq On congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomogeneousPolyCocycleEqOnCongruenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomogeneousPolyCocycleEqOnCongruenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomogeneousPolyCocycleEqOnCongruence
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomogeneousPolyCocycleEqOnCongruenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_homogeneousPolyCocycle_eqOn_congruence : ∀ (N l w : ℕ), 0 < N → l.Prime → l ≠ 2 → ¬ l ∣ N → Odd w → ∀ Φ, IsFam l w (Gam N l) Φ → ∀ n : ℕ, ∃ z : SL(2, ℤ) → MvPolynomial (Fin 2) (ZMod (l ^ n)), IsCoc w (Gam N l) z ∧ Near z (Φ n) := by sorry
