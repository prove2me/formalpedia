-- Prove2me | Theorems.hex_e5.hex_5d.Thm_FD1D_HierarchicalDynamics_finite_average_expected_hazard_bound
-- name    : FD1D.HierarchicalDynamics.finite_average_expected_hazard_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:49.465039+00:00
-- url     : https://prove2.me/theorems/e55dcc89-b2b9-485b-b620-97258dd1af2e
-- title:
--   Hierarchical Dynamics: finite average expected hazard bound
-- statement:
--   Equation (12) for the actual kernel iterates, from an arbitrary initial count
--   law.  No invariance assumption is needed for this potential estimate.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L142-L242
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L142-L242

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.finite_average_expected_hazard_bound
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (hlogA : 200 * Real.log (1 + (m : ℝ) / a) ≤ a)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) + 1 / (T : ℝ) := by sorry
