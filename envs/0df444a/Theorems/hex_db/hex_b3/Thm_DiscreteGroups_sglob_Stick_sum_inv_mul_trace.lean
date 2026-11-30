-- Prove2me | Theorems.hex_db.hex_b3.Thm_DiscreteGroups_sglob_Stick_sum_inv_mul_trace
-- name    : DiscreteGroups.sglob.Stick.sum_inv_mul_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:48.11012+00:00
-- url     : https://prove2.me/theorems/dbb3bbad-8ec4-5788-b01c-50a347f523b7
-- title:
--   Stick: sum inv mul trace
-- statement:
--   The Stick construction uses the sum inv mul trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValOne.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValOne.lean#L9-L42

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain

theorem DiscreteGroups.sglob.Stick.sum_inv_mul_trace (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Fintype k]
    [Algebra (ZMod p) k] :
    ∑ x : k, x⁻¹ * algebraMap (ZMod p) k (Algebra.trace (ZMod p) k x) = -1 := by sorry
