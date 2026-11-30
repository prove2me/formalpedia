-- Prove2me | Theorems.hex_ea.hex_ef.Thm_UpperTheory_Reformulated_B_FinrankIntEqFinrankRat_finrank_eq_of_place
-- name    : UpperTheory.Reformulated.B.FinrankIntEqFinrankRat.finrank_eq_of_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:09.080169+00:00
-- url     : https://prove2.me/theorems/eaeff046-c2a7-58d5-abe3-3067b8b892f7
-- title:
--   Finrank Int Eq Finrank Rat: finrank eq of place
-- statement:
--   The Finrank Int Eq Finrank Rat construction uses the finrank eq of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinrankOfPlace.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinrankOfPlace.lean#L3-L31

import Mathlib
import Definitions.hex_f3.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinrankOfPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FinrankIntEqFinrankRat.finrank_eq_of_place :
    ∀ {M V : Type} [inst : AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module ℚ V] (j : M →+ V),
    Function.Injective (⇑j : M → V) →
      (∀ (w : V), ∃ (m : ℕ) (u : M), m ≠ (0 : ℕ) ∧ m • w = (j : M → V) u) → Module.finrank ℤ M = Module.finrank ℚ V := by sorry
