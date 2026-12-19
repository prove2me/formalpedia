-- Prove2me | Theorems.hex_f0.hex_9a.Thm_QuadraticPST_thm12
-- name    : QuadraticPST.thm12
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:36:36.457133+00:00
-- url     : https://prove2.me/theorems/f09a306b-ff29-57ed-ac58-0fe8ba709233
-- title:
--   Theorem 1.2 · Quadratic and exponential orders for the same quotient
-- statement:
--   For $t=4096$, let $P_t(d)$ and $E_t(d)$ be the minimum numbers of vertices of finite simple graphs realizing $tJ_d$ with singleton ends by pseudo-equitable and ordinary equitable partitions, respectively. Then
--   $$
--   P_{4096}(d)=\Theta(d^2),\qquad
--   \lim_{d\to\infty}\frac{\log E_{4096}(d)}{d}=\log 2.
--   $$
--   The second assertion is equivalently $E_{4096}(d)=2^{d+o(d)}$. The quotient and endpoint conditions are identical in both problems.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 2, Theorem 1.2. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L134-L138

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST

theorem QuadraticPST.thm12 :
    ((fun d : ℕ => (P 4096 d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^2)) ∧
    Tendsto (fun d : ℕ => Real.log (E 4096 d) / (d : ℝ)) atTop (𝓝 (Real.log 2)) := by sorry
