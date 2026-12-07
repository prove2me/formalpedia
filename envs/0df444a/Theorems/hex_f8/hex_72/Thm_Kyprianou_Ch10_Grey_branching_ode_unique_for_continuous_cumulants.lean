-- Prove2me | Theorems.hex_f8.hex_72.Thm_Kyprianou_Ch10_Grey_branching_ode_unique_for_continuous_cumulants
-- name    : Kyprianou.Ch10.Grey.branching_ode_unique_for_continuous_cumulants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:18:30.719327+00:00
-- url     : https://prove2.me/theorems/f872cf4d-4b4e-57c1-a8d7-7d1029c458ef
-- title:
--   Continuous branching cumulants for the same mechanism agree without a large-jump moment assumption
-- statement:
--   A convex mechanism gives a compact linear upper bound and positive starting cumulants stay positive. Local Lipschitz bounds give uniqueness on each positive trajectory range. Continuity in the Laplace parameter then covers zero. Inspired by PaperLib CumulantSemigroup, commit 91adefe6461210c45db016e24d90cbff62062886.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Kyprianou.Ch10
set_option autoImplicit false

/-! PaperLib's positive-branch uniqueness motivates this adapter. Convexity
of the Chapter 10 mechanism gives local Lipschitz bounds on positive
ranges even when the large-jump first moment is infinite. -/

theorem Kyprianou.Ch10.Grey.branching_ode_unique_for_continuous_cumulants
    (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T)
    (t : ℝ) (ht : 0 ≤ t) (hcu : Continuous (u t)) (hcv : Continuous (v t))
    (θ : Time) :
    u t θ = v t θ := by sorry
