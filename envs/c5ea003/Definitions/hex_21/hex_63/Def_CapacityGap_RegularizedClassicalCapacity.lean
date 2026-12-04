-- Prove2me | Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
-- name    : CapacityGap_RegularizedClassicalCapacity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-03T18:21:18.594341+00:00
-- url     : https://prove2.me/theorems/216307b0-e0eb-503d-90b7-7ea287dcce4b
-- title:
--   Regularized Holevo capacity of a finite quantum channel
-- statement:
--   For a finite channel $T$, take the supremum over positive blocklengths of its normalized tensor-power Holevo information in bits. The block index $n$ denotes $n+1$ uses.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/RegularizedHolevo.lean#L131

import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
noncomputable section
namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo

/-- Supremum over all positive normalized actual tensor-power Holevo quantities. -/
def regularizedHolevo (T : FiniteQuantumChannel) : ℝ :=
  sSup (Set.range (normalizedPowerHolevo T.channel))
end Nonadditivity.ActualConsequences.FiniteQuantumChannel


