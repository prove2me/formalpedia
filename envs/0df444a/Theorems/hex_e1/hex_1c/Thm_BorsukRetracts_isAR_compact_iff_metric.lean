-- Prove2me | Theorems.hex_e1.hex_1c.Thm_BorsukRetracts_isAR_compact_iff_metric
-- name    : BorsukRetracts.isAR_compact_iff_metric
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:45:01.161901+00:00
-- url     : https://prove2.me/theorems/e11cfeaf-b47a-5d65-8088-0cb912573107
-- title:
--   Equivalence of $AR(\mathfrak{C})$ and $AR(\mathfrak{M})$ for compacta
-- statement:
--   For any compact metrizable space $X$, $X \in \mathrm{AR}(\mathfrak{C})$ if and only if $X \in \mathrm{AR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter V.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem isAR_compact_iff_metric {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsAR ClassCompactMetrizable.{0} X ↔ IsAR ClassMetrizable.{0} X := by
  sorry
end BorsukRetracts
