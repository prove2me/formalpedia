-- Prove2me | Theorems.hex_fd.hex_95.Thm_UpperTheory_exists_ordinaryProjector_of_eventually_periodic
-- name    : UpperTheory.exists_ordinaryProjector_of_eventually_periodic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:23:10.22158+00:00
-- url     : https://prove2.me/theorems/fd95562c-29ae-474c-95d2-77d61ed734f2
-- title:
--   Upper Theory: exists ordinary Projector of eventually periodic
-- statement:
--   The Upper Theory construction uses the exists ordinary Projector of eventually periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsOrdinaryProjectorOfEventuallyPeriodic.lean#L66-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsOrdinaryProjectorOfEventuallyPeriodic.lean#L66-L158

import Mathlib
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_ordinaryProjector_of_eventually_periodic :
    ∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (V : ℕ → Submodule A M) (T : Module.End A M), Antitone V → (∀ k, ∀ f ∈ V k, T f ∈ V k) → (∀ f, (∀ k, f ∈ V k) → f = 0) → (∀ a : ℕ → M, (∀ k, a (k + 1) - a k ∈ V k) → ∃ L, ∀ k, L - a k ∈ V k) → (∀ f k, ∃ a p : ℕ, (T ^ (a + (p + 1))) f - (T ^ a) f ∈ V k) → ∃ e : Module.End A M, ∀ f k, (∃ J : ℕ, ∀ j, J ≤ j → (T ^ j.factorial) f - e f ∈ V k) ∧ (∃ n : ℕ, (T ^ (n + 1)) (e f) - e f ∈ V k) ∧ (f ∈ V k → e f ∈ V k) ∧ ((∃ n : ℕ, (T ^ (n + 1)) f - f ∈ V k) → e f - f ∈ V k) := by sorry
