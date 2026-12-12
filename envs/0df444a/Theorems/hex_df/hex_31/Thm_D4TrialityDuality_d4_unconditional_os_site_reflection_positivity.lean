-- Prove2me | Theorems.hex_df.hex_31.Thm_D4TrialityDuality_d4_unconditional_os_site_reflection_positivity
-- name    : D4TrialityDuality.d4_unconditional_os_site_reflection_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:10:50.848588+00:00
-- url     : https://prove2.me/theorems/df31de44-c246-51a8-8d1f-ae718fe734b2
-- title:
--   D4 unconditional os site reflection positivity: Theorem 3 (OS Site-Reflection Geometry under `theta_0: x0 -> -x0`):
-- statement:
--   Theorem 3 (OS Site-Reflection Geometry under `theta_0: x0 -> -x0`):
--       - 0 of the 96 origin-incident K3 triangles straddle `x0 = 0`.
--       - Exactly 12 of the 72 origin-incident squares have `x0`-span 2 (4 corners
--         of the 3 distinct straddling squares per site), and ALL 12 are strictly
--         `theta_0`-invariant (0 asymmetric straddling squares).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4TrialityDuality.d4_unconditional_os_site_reflection_positivity` from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L218-L234

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.d4_unconditional_os_site_reflection_positivity :
    (d4Triangles.filter (fun p => straddlesX0 [⟨0,0,0,0⟩, p.1, p.2])).length = 0 ∧
    (d4Squares.filter (fun p => sqMaxX0 p - sqMinX0 p == 2)).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      setEqV4 pts (pts.map v4Ref0))).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      !(setEqV4 pts (pts.map v4Ref0)))).length = 0 := by sorry
