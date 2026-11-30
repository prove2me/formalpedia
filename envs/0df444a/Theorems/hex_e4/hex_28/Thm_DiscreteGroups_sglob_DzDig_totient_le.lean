-- Prove2me | Theorems.hex_e4.hex_28.Thm_DiscreteGroups_sglob_DzDig_totient_le
-- name    : DiscreteGroups.sglob.DzDig.totient_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:26:54.407322+00:00
-- url     : https://prove2.me/theorems/e428e6c9-39f8-46b0-a4d3-f9e99bc61d8d
-- title:
--   Dz Dig: totient le
-- statement:
--   The Dz Dig construction uses the totient le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L56-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L56-L99

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset

theorem DiscreteGroups.sglob.DzDig.totient_le {N e n k k' p : ℕ} (hN : 0 < N) (he : 0 < e)
    (hno : ∀ j < n, ¬ k' ≡ k * p ^ j [MOD N])
    (hm : ∀ u < N, N.Coprime u → ∃ j < n, p ^ j * (u * k % N) % N / e = u * k' % N / e) :
    N.totient ≤ n * (2 * (e - 1)) := by sorry
