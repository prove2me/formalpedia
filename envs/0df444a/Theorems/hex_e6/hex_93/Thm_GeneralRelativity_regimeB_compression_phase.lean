-- Prove2me | Theorems.hex_e6.hex_93.Thm_GeneralRelativity_regimeB_compression_phase
-- name    : GeneralRelativity.regimeB_compression_phase
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-11T23:00:53.523503+00:00
-- url     : https://prove2.me/theorems/e693fb8d-a996-51fc-8012-47de20a91870
-- title:
--   Regime-B compression phase at the collapsed state
-- statement:
--   In the Regime-B family the collapsed state J = 0 is a compression-stationary and compression-convex state iff t >= 0.
-- source:
--   A. Vergara Gil, Geometric Thermodynamics of Spacetime, 2026.

import Mathlib
import Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB

namespace GeneralRelativity

/-- In the Regime-B family the collapsed state J = 0 is a compression phase iff t >= 0. -/
theorem regimeB_compression_phase (t : Real) :
    isCompressionPhase t 0 0 0 0 <-> t >= 0 := by
  sorry

end GeneralRelativity
