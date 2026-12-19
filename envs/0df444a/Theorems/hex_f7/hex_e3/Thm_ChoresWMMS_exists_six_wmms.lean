-- Prove2me | Theorems.hex_f7.hex_e3.Thm_ChoresWMMS_exists_six_wmms
-- name    : ChoresWMMS.exists_six_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:23:17.051418+00:00
-- url     : https://prove2.me/theorems/f7e3e446-9cb7-5a43-8045-a8926d417de5
-- title:
--   Every chore instance admits a $6$-WMMS allocation
-- statement:
--   This strengthens the main existence result of the paper (12-WMMS, Section 4, p. 9) by a factor of 2.
--
--   Let $I=(N,M,w,v)$ have finitely many agents with positive weights and finitely many items with nonnegative additive costs. Then there is an allocation $A=(A_1,\dots,A_n)$ with
--   $$
--   v_i(A_i)\le6\cdot\mathrm{WMMS}_i\qquad\text{for every agent }a_i.
--   $$
--
--   Consequently, the optimal universal approximation ratio for WMMS with chores lies in $[2,6]$, using the lower bound of Theorem 4.
--
--   The argument does not go through canonical instances and Algorithm 1. It follows the linear-programming approach of Nguyen, Elbassioni and Rothe (*Improving the Bounds on Approximating Weighted Maximin Share for Chores*), who obtain the stronger constant $4.1243$. Their multiscale integral is replaced by a dyadic grid, which yields a fractional allocation with load at most $4\,\mathrm{WMMS}_i$ on eligible pairs. Shmoys–Tardos rounding then adds at most one item of cost at most $2\,\mathrm{WMMS}_i$ per agent.
-- source:
--   Strengthens arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), main result (12-WMMS), Section 4.1, p. 9. Method after Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores' (LP relaxation + rounding, 4.124-WMMS), discretized to a dyadic grid; rounding by Shmoys-Tardos (Math. Programming 62, 1993).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem exists_six_wmms (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 6 A := by sorry

end ChoresWMMS
