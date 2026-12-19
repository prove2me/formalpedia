-- Prove2me | Theorems.hex_ea.hex_4b.Thm_DynThreshRD_sparse_running_density
-- name    : DynThreshRD.sparse_running_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:04.019285+00:00
-- url     : https://prove2.me/theorems/ea4bc1ec-b619-54de-8797-ca620169d10d
-- title:
--   Running density in the sparse one-visit design
-- statement:
--   At every time and for every history, the restriction of the one-visit running law to real values has the specified nonnegative density. An unscheduled period has zero real density. At a scheduled visit the real density is flat on the reference interval, or equals the rescaled bump there in the odd active class. The mass left over after integration is placed at minus infinity. This verifies the density definition in Assumption 3 for the counterexample.
-- source:
--   Counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.5 (C.32), pp. 50–52; Assumption 3, p. 6.

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign

namespace DynThreshRD
open SparseDesign in
theorem sparse_running_density : IsRunningDensity model ⊤ density := by sorry
end DynThreshRD
