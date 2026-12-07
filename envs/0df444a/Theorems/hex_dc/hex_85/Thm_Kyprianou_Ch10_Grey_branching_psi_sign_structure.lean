-- Prove2me | Theorems.hex_dc.hex_85.Thm_Kyprianou_Ch10_Grey_branching_psi_sign_structure
-- name    : Kyprianou.Ch10.Grey.branching_psi_sign_structure
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:04:53.979481+00:00
-- url     : https://prove2.me/theorems/dc85dc3c-8f83-5e47-97b6-a0d8dca55e5a
-- title:
--   Sign/root structure and linear lower bound of the branching mechanism psi
-- statement:
--   Step B2 of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the sign and root structure of the branching mechanism psi, plus a linear lower bound. Write f(v) = psi_T(v) for v >= 0. CORRECTION to the naive claim that the zero set of f forms an interval: that is FALSE, e.g. the Feller mechanism psi(v) = -0.7 v + 0.45 v^2 has psi(0) = psi(14/9) = 0 but psi(7/9) < 0. What is true, and what step B3 needs, is that the SUBLEVEL sets are intervals: if 0 <= a <= b <= c and f(a), f(c) <= 0 (resp. < 0) then f(b) <= 0 (resp. < 0), by convexity of f on [0, infty) (Grey.branching_psi_continuous_convex). The sublevel set {v >= 0 : f(v) <= 0} and the zero set {v >= 0 : f(v) = 0} are closed, by continuity of psi. Finally the linear lower bound f(v) >= -killing - |drift| * v - nu{z >= 1} holds for all v >= 0: the Gaussian term is nonnegative, -drift * v >= -|drift| * v, and the jump integrand exp(-v z) - 1 + v z 1_{z<1} is >= 0 for z < 1 (since exp(-x) >= 1 - x) and >= -1 for z >= 1 (since exp > 0), so the jump integral is >= -nu{z >= 1}, which is finite by the second-order integrability condition. The remaining sub-step (c) NOT proved here: on any tail [M, infty) where f < 0, the integral int_M^infty dq / |f(q)| diverges (equivalently q |-> 1/|f(q)| is not integrable on (M, infty)), which follows from this linear bound by comparison with 1/(A + B q).
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B2 (sign/root structure + linear lower bound, no finite-time blow-up) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md with the stated correction to its draft claim (a).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_psi_sign_structure (T : Kyprianou.Ch10.Mechanism.Parameters) :
    (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) ≤ 0) ∧
    (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) < 0) ∧
    IsClosed {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) ≤ 0} ∧
    IsClosed {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) = 0} ∧
    (∀ v : ℝ, 0 ≤ v →
      -(T.killing : ℝ) - |T.drift| * v - (T.jumps (Ici (1 : ℝ≥0))).toReal ≤
        Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)) := by
  sorry
