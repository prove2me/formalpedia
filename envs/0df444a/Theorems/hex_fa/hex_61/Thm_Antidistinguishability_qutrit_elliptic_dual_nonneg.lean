-- Prove2me | Theorems.hex_fa.hex_61.Thm_Antidistinguishability_qutrit_elliptic_dual_nonneg
-- name    : Antidistinguishability.qutrit_elliptic_dual_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:44:31.979777+00:00
-- url     : https://prove2.me/theorems/fa6157f8-6a6f-506e-b2db-cc1460d0c7f0
-- title:
--   Constructive Positivity of the Qutrit Elliptic Dual Witness on $v^\perp$
-- statement:
--   Let $a, b, c, t_1, t_2, u_0, u_1, u_2 \in \mathbb{Z}$ with $t_1 > 0$, $t_2 > 0$, satisfying the cleared-denominator elliptic condition $b^2 t_2 + c^2 t_1 \le a^2 t_1 t_2$ (i.e. $\frac{b^2}{t_1} + \frac{c^2}{t_2} \le a^2$) and orthogonality $a u_0 + b u_1 + c u_2 = 0$. Then the quadratic form of $H = \mathrm{diag}(-1, t_1, t_2)$ is nonnegative on $u$:
--
--   $$0 \;\le\; (a^2 t_1 t_2)\bigl(t_1 u_1^2 + t_2 u_2^2 - u_0^2\bigr).$$
--
--   Applied to upward eigenvalue perturbations of the $n=5$ equimodular circulant matrix, this constructively certifies strictly non-antidistinguishable 5-state ensembles converging to $\sqrt{3/8}$, proving tightness of JRS Corollary 5.4 at $n = 5$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `qutrit_elliptic_lagrange_identity` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L214-L247

theorem Antidistinguishability.qutrit_elliptic_dual_nonneg (a b c t1 t2 u0 u1 u2 : Int)
    (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hellip : b * b * t2 + c * c * t1 ≤ a * a * t1 * t2)
    (horth : a * u0 + b * u1 + c * u2 = 0) :
    0 ≤ (a * a * t1 * t2) * (t1 * (u1 * u1) + t2 * (u2 * u2) - u0 * u0) := by sorry
