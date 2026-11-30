-- Prove2me | Theorems.hex_f4.hex_7c.Thm_DiscreteGroups_sglob_LConv_Comm_comm_of_mem
-- name    : DiscreteGroups.sglob.LConv.Comm.comm_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:16:56.513264+00:00
-- url     : https://prove2.me/theorems/f47c4c53-08e3-5c12-810d-4e45492ff87e
-- title:
--   Comm: comm of mem
-- statement:
--   The Comm construction uses the comm of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L116-L123

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.LConv.Comm.comm_of_mem {ι : Type*} (a : ι → Module.End ℂ V) (y : Module.End ℂ V)
    (hy : ∀ i, a i * y = y * a i) {x : Module.End ℂ V} (hx : x ∈ Algebra.adjoin ℂ (Set.range a)) :
    x * y = y * x := by sorry
