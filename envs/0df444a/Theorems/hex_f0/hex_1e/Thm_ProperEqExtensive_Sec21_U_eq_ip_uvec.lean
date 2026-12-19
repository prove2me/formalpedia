-- Prove2me | Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec
-- name    : ProperEqExtensive.Sec21.U_eq_ip_uvec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:17.152416+00:00
-- url     : https://prove2.me/theorems/f01e56dd-1591-5b43-b663-de68ba1ba012
-- title:
--   Sequence-form utility is linear in the own strategy: $u_i(y,x_{-i})=\langle u_i(\cdot,x_{-i}),y\rangle$
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form with utilities $u_i(x)=\sum_z\mathrm{pay}_i(z)\prod_jx_j[\sigma_j(z)]$. Let $u_i(\cdot,x_{-i})\in\mathbb R^{\Sigma_i}$ be player $i$'s utility vector, the vector of coefficients of $x_i$. Then the utility is linear in the player's own strategy:
--
--   $$u_i(y,x_{-i})=\langle u_i(\cdot,x_{-i}),\,y\rangle\quad\text{for every } y\in\mathbb R^{\Sigma_i},\qquad\text{in particular}\quad u_i(x)=\langle u_i(\cdot,x_{-i}),\,x_i\rangle .$$
--
--   This is the identity behind the sequence-form approach of Section 2.1. Since each leaf involves exactly one sequence of player $i$, the utility is linear in $x_i$. Best responses are then linear optimization problems over the sequence-form polytope $X_i$, and LP (3) defining $u^\ast(\sigma)$ is an LP in exactly this objective.
--
--   **Formalization Note** The utility is `EFG.U`, the utility vector `EFG.uvec`, and the inner product `ip`. The deviation $(y,x_{-i})$ is `Function.update x i y`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): sequence-form utilities and utility vectors.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem U_eq_ip_uvec (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y ∧ Γ.U i x = ip (Γ.uvec i x) (x i) := by sorry

end ProperEqExtensive.Sec21
