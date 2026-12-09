-- Prove2me | Theorems.hex_fa.hex_8b.Thm_Noba2021_Bridges_smoothJumpPayoffIntegrable
-- name    : Noba2021.Bridges.smoothJumpPayoffIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:22:28.608466+00:00
-- url     : https://prove2.me/theorems/fa8b67be-4fbb-55b9-9136-255613e92a62
-- title:
--   Absolute integrability of the jump generator of a smooth Lipschitz payoff
-- statement:
--   Use the quadratic Taylor bound on small jumps and the first moment on large jumps.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.smoothJumpPayoffIntegrable (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} ν)
    (w d : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (C : ℝ)
    (hT : ∀ x z, |w (x+z)-w x-d x*z| ≤ C*z^2) :
    ∀ x, Integrable (jumpIntegrand w d x) ν := by sorry
