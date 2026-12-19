-- Prove2me | Theorems.hex_f6.hex_c6.Thm_BorsukRetracts_finite_connectedComponents_of_isANR_compact
-- name    : BorsukRetracts.finite_connectedComponents_of_isANR_compact
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:13:52.852488+00:00
-- url     : https://prove2.me/theorems/f6c6306d-b412-56ea-9d6b-824bfc6f0780
-- title:
--   Compact $ANR$ spaces have finitely many connected components
-- statement:
--   Every compact $\mathrm{ANR}(\mathfrak{C})$ space has only finitely many connected components.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter VII.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem finite_connectedComponents_of_isANR_compact {X : Type} [TopologicalSpace X]
    (hX : IsANR ClassCompactMetrizable.{0} X) :
    Finite (ConnectedComponents X) := by
  sorry
end BorsukRetracts
