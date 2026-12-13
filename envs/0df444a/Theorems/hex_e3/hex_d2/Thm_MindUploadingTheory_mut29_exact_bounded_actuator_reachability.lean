-- Prove2me | Theorems.hex_e3.hex_d2.Thm_MindUploadingTheory_mut29_exact_bounded_actuator_reachability
-- name    : MindUploadingTheory.mut29_exact_bounded_actuator_reachability
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:44:43.07203+00:00
-- url     : https://prove2.me/theorems/e3d23419-4fcc-5813-93f3-e637a5518b81
-- title:
--   C02-L1: exact finite-time actuator limit
-- statement:
--   For the scalar integrator driven by any continuous actuator signal with absolute value at most v, a target g is reachable from b at time T exactly when its distance is at most v times T. This gives a concrete necessary and sufficient actuator capacity condition that no internal controller can evade. Zero speed and zero time are included.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C02 and C02-L1/L2. The selected class is continuous open-loop controls on real normed vector spaces with global well-posedness. The coordinate-change conditions are sufficient conditions proved from derivatives, not an assumed correspondence of complete trajectories.

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut29_exact_bounded_actuator_reachability (v T b g : ℝ) (hv : 0 ≤ v) (hT : 0 ≤ T) :
    b ∈ MUT_ReachAt (MUT_BoundedActuator v) {g} T ↔ |g-b| ≤ v*T := by sorry

end MindUploadingTheory
