-- Prove2me | Theorems.hex_e3.hex_22.Thm_UpperTheory_HF_frob_h_order
-- name    : UpperTheory.HF.frob_h_order
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:12:53.68762+00:00
-- url     : https://prove2.me/theorems/e3226d66-01e1-4ac8-b23a-640a57ff2385
-- title:
--   HF: frob h order
-- statement:
--   The HF construction uses the frob h order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/FrobHOrder.lean#L62-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/FrobHOrder.lean#L62-L138

import Definitions.hex_63.hex_88.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_SizeDefs
import Definitions.hex_a5.hex_4f.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_FrobGSpec
import Definitions.hex_67.hex_9e.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_FrobHOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField IntermediateField Ideal Formalism.FrobeniusOrbits Formalism.HC
open scoped Pointwise

theorem UpperTheory.HF.frob_h_order :
    ∀ (φ : Frame) (H : HostAx φ) (p : ℕ), p.Prime → ¬ p ∣ H.condN →
      (∀ j : ℕ, orderOf (φ.hH (H.frobG p).2) ≤ 2 ^ j ↔
        ((p : ZMod (2 ^ (φ.e + 2 - j))) = 1 ∨ (p : ZMod (2 ^ (φ.e + 2 - j))) = -1)) ∧
      (∃ j ≤ φ.e, orderOf (φ.hH (H.frobG p).2) = 2 ^ j) ∧
      2 ^ (φ.e + 2) ≤ (p + 1) * orderOf (φ.hH (H.frobG p).2) ∧
      (φ.hH (H.frobG p).2 = 1 ↔ ((p : ZMod (2 ^ (φ.e + 2))) = 1 ∨ (p : ZMod (2 ^ (φ.e + 2))) = -1)) := by sorry
