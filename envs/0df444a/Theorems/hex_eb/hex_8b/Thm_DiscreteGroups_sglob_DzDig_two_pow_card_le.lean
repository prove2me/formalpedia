-- Prove2me | Theorems.hex_eb.hex_8b.Thm_DiscreteGroups_sglob_DzDig_two_pow_card_le
-- name    : DiscreteGroups.sglob.DzDig.two_pow_card_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:37.261222+00:00
-- url     : https://prove2.me/theorems/eb8bdb10-4da6-4483-93de-3878ee849184
-- title:
--   Dz Dig: two pow card le
-- statement:
--   The Dz Dig construction uses the two pow card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L116-L119

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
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

theorem DiscreteGroups.sglob.DzDig.two_pow_card_le {N : ℕ} (hN : 0 < N) : 2 ^ #N.primeFactors ≤ N := by sorry
