-- Prove2me | Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
-- name    : CapacityGap_SMFiniteTiltDefs
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:21.29511+00:00
-- url     : https://prove2.me/theorems/db111f3f-c886-5a9b-ae2b-da4a23cf5835
-- title:
--   SMFinite Tilt Defs (CapacityGap)
-- statement:
--   Contribution of one omitted coordinate to the tilted purity, in bits.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltDefs.lean

import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace Nonadditivity.SMFiniteTilt

/-- Contribution of one omitted coordinate to the tilted purity, in bits. -/
def gain (p η c g : ℝ) : ℝ :=
  Real.logb 2 (1-η) + (g/p)*Real.logb 2 ((1-η+η*p*c)/(1-η))

end Nonadditivity.SMFiniteTilt


