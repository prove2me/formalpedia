-- Prove2me | Theorems.hex_f4.hex_c3.Thm_DiscreteGroups_sglob_DzDig_e_mul_dsum
-- name    : DiscreteGroups.sglob.DzDig.e_mul_dsum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:27.902155+00:00
-- url     : https://prove2.me/theorems/f4c3522c-1ff4-49f9-a38f-de633061724e
-- title:
--   Dz Dig: e mul dsum
-- statement:
--   The Dz Dig construction uses the e mul dsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L27-L33

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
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

theorem DiscreteGroups.sglob.DzDig.e_mul_dsum {p n a : ℕ} (hp : 2 ≤ p) (ha : a < p ^ n - 1) :
    ee p n * Stick.dsum p a = ∑ i ∈ range n, p ^ i * a % (p ^ n - 1) := by sorry
