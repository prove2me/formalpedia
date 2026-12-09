-- Prove2me | Theorems.hex_eb.hex_5b.Thm_RHX1000000_Run_E30_blk5
-- name    : RHX1000000.Run.E30.blk5
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:36:55.374445+00:00
-- url     : https://prove2.me/theorems/eb5b7bc0-f74c-4a1b-95b8-8a2eb18df741
-- title:
--   Evaluator run at the centre of edge piece 30 at height 1000000, block 5
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of edge piece 30 at height $10^6$, run for $30000$ steps from the state `S30`, ends in the state `S36` (states from the definitions `RHX1E6_RunE30`).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_19.hex_05.Def_RHX1E6_RunE30
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.E30

theorem blk5 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨17, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S30 = S36 := by
  sorry

end RHX1000000.Run.E30
