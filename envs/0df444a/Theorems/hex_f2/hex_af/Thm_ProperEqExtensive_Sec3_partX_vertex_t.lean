-- Prove2me | Theorems.hex_f2.hex_af.Thm_ProperEqExtensive_Sec3_partX_vertex_t
-- name    : ProperEqExtensive.Sec3.partX_vertex_t
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:42.240572+00:00
-- url     : https://prove2.me/theorems/f2af5fe4-4d1d-50ba-8729-596bebe2c69d
-- title:
--   Partition polytope: every vertex is $\bot$ or has $t=0$
-- statement:
--   In the Partition construction of Theorem 3.3, let $w\in\mathbb Z^d$ and
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}.$$
--
--   Then every vertex (extreme point) $s=(t,z)$ of $X$ satisfies
--
--   $$s=\bot=(1,0)\qquad\text{or}\qquad t=0 .$$
--
--   Consequently, for any distribution $\lambda$ over the vertices of $X$ with expectation $x=(t^*,z^*)$, the first coordinate is $t^*=\lambda(\bot)$. This is the observation "$t$ is precisely the probability of playing $\bot$" in the proof of Theorem 3.3. It is what lets the analysis of Lemmas 3.5–3.6 compare $1-\langle w,z^*\rangle$ with $2t^*=2\lambda(\bot)$.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$. $\bot$ is `Pi.single 0 1`, and extreme points are `Set.extremePoints ℝ (partX w)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 3.3 ("t is precisely the probability of playing ⊥", and the classification of P1's pure strategies), p. 8 (PDF p. 10).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_vertex_t {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) : s = Pi.single 0 1 ∨ s 0 = 0 := by sorry

end ProperEqExtensive.Sec3
