-- Prove2me | Theorems.hex_e0.hex_93.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_takeWeights
-- name    : OAI.Computability.BorderVNP.CellSparse.Packet.Emit.measured_takeWeights
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:47.24048+00:00
-- url     : https://prove2.me/theorems/e09374e0-c7f3-5c24-a9a6-4e78da5dfde7
-- title:
--   A degree-nine cost bound for taking a prefix of a list of weights
-- statement:
--   The procedure takes the first $i$ entries of a list of natural numbers, or the entire list if $i$ exceeds its length. If $s$ is the length of the encoded pair of list and index, the procedure's charge is at most $K(s+1)^9$ for a constant $K$ independent of the input. The charge includes the running cost, both word lengths and one separator.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellBoxPrimitiveMeter.lean#L44

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.BorderVNP.CellBoxPrimitiveMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000


theorem measured_takeWeights :
    Procedure.Measured (fun x => (prodCode Typed.naturals Nat.bits x).length) 9 takeWeights id := by sorry

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
