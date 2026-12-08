-- Prove2me | Theorems.hex_e5.hex_d1.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_subtotalGuards_meter_static_width
-- name    : OAI.Computability.BorderVNP.CellSparse.Packet.Emit.subtotalGuards_meter_static_width
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T20:11:52.22573+00:00
-- url     : https://prove2.me/theorems/e5d151f9-89d4-57b6-8eda-59ed86019776
-- title:
--   Polynomial transition bound for subtotal guards
-- statement:
--   Fix the constants governing directory mass, factor tables, raw and compact field widths and report lengths. Under these bounds and positive $L$, the subtotal guard procedure on the original directory takes at most $K(M+E+1)^{63}L^t$ transitions with uniform positive $K,t$.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellSubtotalPhysicalCost.lean#L70

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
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
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CellSubtotalPhysicalCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator


theorem subtotalGuards_meter_static_width (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by sorry

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
