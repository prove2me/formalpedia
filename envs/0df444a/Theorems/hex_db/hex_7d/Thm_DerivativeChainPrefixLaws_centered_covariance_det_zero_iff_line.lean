-- Prove2me | Theorems.hex_db.hex_7d.Thm_DerivativeChainPrefixLaws_centered_covariance_det_zero_iff_line
-- name    : DerivativeChainPrefixLaws.centered_covariance_det_zero_iff_line
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:37:49.980576+00:00
-- url     : https://prove2.me/theorems/db7d12fa-3807-539c-9797-a31cfae00d1e
-- title:
--   Zero covariance determinant characterizes collinear points
-- statement:
--   Let $a_0,\dots,a_n\in\mathbb C$ have centroid $\bar a$, and let
--   $$\Sigma=\frac1{n+1}\sum_{i=0}^nv_iv_i^{\mathsf T},$$
--   where $v_i\in\mathbb R^2$ is the real vector of $a_i-\bar a$.
--
--   **Claim.** $\det\Sigma=0$ if and only if all $a_i$ lie on a common line in the plane.
-- source:
--   Derivative-chain formalization, Lean module CenteredDeficitCollinearity (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.centered_covariance_det_zero_iff_line (n : ℕ) (a : Fin (n+1) → ℂ) :
    (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0 ↔ OnComplexLine a := by sorry
