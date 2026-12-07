-- Prove2me | Theorems.hex_31.hex_74.Thm_BorelGraphMission_freeShiftBaireKernel
-- name    : BorelGraphMission.freeShiftBaireKernel
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:13:52.141282+00:00
-- url     : https://prove2.me/theorems/3174085b-478d-5d81-9b78-794260186803
-- title:
--   Baire-property kernels on free-group shifts
-- statement:
--   For $n\ge2$, the positive-generator digraph on the free part of the binary shift of the free group of rank $n$ admits a kernel with the Baire property.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), Theorem 5.1, positive category clause

import Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli

set_option autoImplicit false

namespace BorelGraphMission
open MeasureTheory

theorem freeShiftBaireKernel (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Set (binaryFreePart n), HasBaireProperty A ∧ (binaryFreeShiftDigraph n).IsKernel A := by sorry

end BorelGraphMission
