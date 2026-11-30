-- Prove2me | Theorems.hex_f0.hex_f4.Thm_EthierKurtz_boundaryDiffusionGraph_isClosed
-- name    : EthierKurtz.boundaryDiffusionGraph_isClosed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:20.674268+00:00
-- url     : https://prove2.me/theorems/f0f478bf-a943-5c03-a52f-8c903d5d6688
-- title:
--   The boundary diffusion graph is closed
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$ and let $a,b$ be continuous on the open interval $I^\circ=(r_0,r_1)$ with $a>0$ there; fix an interior reference point $r$ and any boundary parameters $q=(q_0,q_1)$. Let $\mathcal A\subset C(\bar I)\times C(\bar I)$ be the graph of the diffusion operator
--
--   $$
--   Gf=\frac a2 f''+bf'
--   $$
--
--   with the Feller boundary conditions of Ethier–Kurtz, Chapter 8, (1.8)–(1.11) (no condition at entrance or natural endpoints, $Gf\to0$ at exit endpoints, and $q_i\lim Gf=(-1)^i(1-q_i)\lim e^{B}f'$ at regular endpoints, where $B(x)=\int_r^x 2b/a$).
--
--   Then $\mathcal A$ is closed in $C(\bar I)\times C(\bar I)$ with the product of the uniform norms: if $(f_n,Gf_n)\in\mathcal A$, $f_n\to f$ and $Gf_n\to g$ uniformly on $\bar I$, then $f$ is $C^2$ on $I^\circ$, $Gf=g$, and $f$ satisfies the same boundary conditions.
--
--   Closedness identifies the closure appearing in the Feller generation theorem (Ethier–Kurtz, Chapter 4, Theorem 2.2) with the graph itself, which is why Theorem 8.1.1 can assert that the graph is exactly the generator.
--
--   **Formalization Note** The graph is the Lean set `boundaryDiffusionGraph r₀ r₁ a b r q`; continuity of the coefficients and positivity of $a$ are only assumed on the open interior.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, proof of Theorem 1.1, equations (1.1)-(1.11), pp. 366-367; hypotheses of Chapter 4, Theorem 2.2, p. 165. https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_isClosed
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ) :
    IsClosed (boundaryDiffusionGraph r₀ r₁ a b r q) := by sorry
