-- Prove2me | Theorems.hex_ea.hex_27.Thm_UpperTheory_Reformulated_B_Qi34_mem_flagSub_iff
-- name    : UpperTheory.Reformulated.B.Qi34.mem_flagSub_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:54.931936+00:00
-- url     : https://prove2.me/theorems/ea27d214-02d4-4593-aa0c-6ecc79f6de78
-- title:
--   Qi34: mem flag Sub iff
-- statement:
--   The Qi34 construction uses the mem flag Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemFlagSubIff.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemFlagSubIff.lean#L12-L32

import Mathlib
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi34.mem_flagSub_iff :
    ∀ {F : Type} [inst : Field F] {n : ℕ} (i : ℕ) (x : Fin n → F),
      x ∈ UpperTheory.Reformulated.B.Qi34.flagSub (Pi.basisFun F (Fin n)) i ↔ ∀ (j : Fin n), i ≤ (↑j : ℕ) → x j = (0 : F) := by sorry
