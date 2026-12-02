-- Prove2me | Theorems.hex_e8.hex_78.Thm_DynPrincipalAgent_HJB_barrier_gap
-- name    : DynPrincipalAgent.HJB.barrier_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:05:45.526189+00:00
-- url     : https://prove2.me/theorems/e878d8e8-dcd0-53c9-96dc-04dd409fc32e
-- title:
--   The barriers satisfy $\underline L^\theta_t+1/\Lambda_0\le\overline L^\theta_t$
-- statement:
--   Let the model data satisfy Assumptions 2.2 and 3.1, and recall the two barriers of (2.17) and (3.1),
--   $$\overline L^\theta_t=\int_t^Tf(\theta;s,C_0)\,ds,\qquad \underline L^\theta_t=R^\theta_t-c^\theta_t,$$
--   and the domain $D_\theta=\{(t,x):0\le t<T,\ \underline L^\theta_t<x\le\overline L^\theta_t\}$. For every type $\theta$ and every $t\in[0,T)$,
--   $$\underline L^\theta_t+\frac1{\Lambda_0}\;\le\;\overline L^\theta_t ,$$
--   and consequently $(t,\overline L^\theta_t)\in D_\theta$.
--
--   Thus the two barriers stay a uniform distance $1/\Lambda_0$ apart, so every time slice of $D_\theta$ is a nondegenerate interval. It contains its upper endpoint, where the boundary condition $u(\theta;t,\overline L^\theta_t)=-C_0(T-t)$ of the principal's problem is imposed.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 12, eq. (3.1) (lower barrier and domain D_θ), with Assumption 2.7 (i) (R ≤ L̄, p. 11) and Assumption 3.1 (i) (c ≥ 1/Λ₀, p. 12).

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem barrier_gap {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h31 : M.A31) (θ : Θ) {t : ℝ}
    (h0 : 0 ≤ t) (hT : t < M.T) :
    M.Lund θ t + 1 / M.Λ₀ ≤ M.Lbar θ t ∧ (t, M.Lbar θ t) ∈ M.D θ := by sorry
end DynPrincipalAgent.HJB
