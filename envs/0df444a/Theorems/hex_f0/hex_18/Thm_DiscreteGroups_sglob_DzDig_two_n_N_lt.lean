-- Prove2me | Theorems.hex_f0.hex_18.Thm_DiscreteGroups_sglob_DzDig_two_n_N_lt
-- name    : DiscreteGroups.sglob.DzDig.two_n_N_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:27:11.687183+00:00
-- url     : https://prove2.me/theorems/f0180e76-bfc2-4011-b2f9-006e3ddd73dc
-- title:
--   Dz Dig: two n N lt
-- statement:
--   The Dz Dig construction uses the two n N lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L121-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L121-L158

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

theorem DiscreteGroups.sglob.DzDig.two_n_N_lt {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (h16 : 16 * n ^ 2 < p) :
    2 * n * (p ^ n - 1) < (p - 1) * (p ^ n - 1).totient := by sorry
