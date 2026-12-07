-- Prove2me | Theorems.hex_e5.hex_16.Thm_Antidistinguishability_concave_quadratic_endpoint_min
-- name    : Antidistinguishability.concave_quadratic_endpoint_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:47:26.183295+00:00
-- url     : https://prove2.me/theorems/e5163e49-39a5-5ec2-b2a5-1c769057aa7a
-- title:
--   Concave Quadratic Endpoint Minimum Principle on $[l, h]$
-- statement:
--   Let $a, b, \mathrm{lo}, \mathrm{hi}, x, \mathrm{min\_v} \in \mathbb{Z}$ with $b \ge 0$ and $\mathrm{lo} \le x \le \mathrm{hi}$. If the concave quadratic $f(u) = au - bu^2$ satisfies $f(\mathrm{lo}) \ge \mathrm{min\_v}$ and $f(\mathrm{hi}) \ge \mathrm{min\_v}$ at both endpoints, then it exceeds $\mathrm{min\_v}$ on the entire interval:
--
--   $$\mathrm{min\_v} \;\le\; a x - b x^2.$$
--
--   This certifies that the quadratic Regime 2a excess bound stays strictly above $944 \times 10^{-6}$ across the full parameter interval $[3/1000, 3/100]$ solely from exact endpoint evaluations.
--
--   **Formalization Note** Constructive convex-combination identity over `Int` avoiding rational division (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L437-L493

theorem Antidistinguishability.concave_quadratic_endpoint_min (a b lo hi x min_v : Int)
    (hb : 0 ≤ b) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hA : min_v ≤ a * lo - b * (lo * lo))
    (hB : min_v ≤ a * hi - b * (hi * hi)) :
    min_v ≤ a * x - b * (x * x) := by sorry
