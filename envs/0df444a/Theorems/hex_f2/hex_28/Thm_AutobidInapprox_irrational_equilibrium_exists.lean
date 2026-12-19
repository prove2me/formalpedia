-- Prove2me | Theorems.hex_f2.hex_28.Thm_AutobidInapprox_irrational_equilibrium_exists
-- name    : AutobidInapprox.irrational_equilibrium_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:45:40.23031+00:00
-- url     : https://prove2.me/theorems/f2283f18-dd41-584e-968a-11ade87ac17c
-- title:
--   The irrational autobidding equilibrium exists: $m=((5+\sqrt5)/2,(5+\sqrt5)/4)$
-- statement:
--   This is the existence half of the irrational-equilibrium example illustrating footnote 5 of the paper: exact autobidding equilibria (Definition 2.1) can be supported on irrational numbers.
--
--   Consider the plain instance (no reserve prices) with two autobidders, three items, multiplier cap $M=4$, and rational values
--   $$v=\begin{pmatrix}1&1&0\\0&2&1\end{pmatrix}.$$
--   The multipliers and allocation
--   $$\boldsymbol m=\Big(\frac{5+\sqrt5}{2},\ \frac{5+\sqrt5}{4}\Big),\qquad \boldsymbol x=\begin{pmatrix}1&\frac{3-\sqrt5}{2}&0\\[2pt]0&\frac{\sqrt5-1}{2}&1\end{pmatrix}$$
--   form an autobidding equilibrium.
--
--   Together with `AutobidInapprox.irrational_equilibrium`, which shows that every equilibrium of this instance has these multipliers, this exhibits an instance with rational data whose equilibrium exists (Proposition 2.4) but is necessarily irrational. This motivates the approximate equilibria of Definition 2.5.
--
--   **Formalization Note** Autobidders and items are indexed from $0$, and the instance is written with zero reserve prices and zero signals.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9, footnote 5 (citing Filos-Ratsikas et al. 2024), Definition 2.1 and Proposition 2.4; the concrete instance is ours

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **The irrational equilibrium exists** (arXiv:2602.09110v1, p. 9, footnote 5; Proposition 2.4).
In the plain instance with values `v = ((1,1,0),(0,2,1))` and `M = 4`, the multipliers
`m = ((5+√5)/2, (5+√5)/4)` together with the allocation `x₀ = (1, (3−√5)/2, 0)`,
`x₁ = (0, (√5−1)/2, 1)` form an autobidding equilibrium (Definition 2.1). -/
theorem irrational_equilibrium_exists :
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsEquilibrium ![(5 + √5) / 2, (5 + √5) / 4]
        ![![1, (3 - √5) / 2, 0], ![0, (√5 - 1) / 2, 1]] := by
  sorry

end AutobidInapprox
