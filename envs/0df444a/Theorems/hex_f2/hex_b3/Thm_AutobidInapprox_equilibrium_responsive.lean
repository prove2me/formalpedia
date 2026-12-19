-- Prove2me | Theorems.hex_f2.hex_b3.Thm_AutobidInapprox_equilibrium_responsive
-- name    : AutobidInapprox.equilibrium_responsive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:22:40.015915+00:00
-- url     : https://prove2.me/theorems/f2b392fb-3d71-5170-a6f0-22b4bd156a76
-- title:
--   An equilibrium is a responsive learning sequence
-- statement:
--   This is the completeness side of Theorem 4.9: an autobidding equilibrium yields a responsive learning sequence with the same welfare. The YES case for equilibria therefore carries over to responsive learning sequences.
--
--   Consider an autobidding instance with at least one autobidder, no reserve prices and no signals. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium (Definition 2.1) whose multipliers satisfy Item 2 of Definition 4.7,
--   $$m_i\ \ge\ m_{{\rm safe},i}\qquad\text{for every autobidder } i .$$
--   Fix $T\ge 1$ and parameters $\alpha\ge 0$, $\beta\ge 0$ and $\mu$. Then the constant sequence $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})=(\boldsymbol m,\boldsymbol x)$, $t=1,\dots,T$:
--
--   1. is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7);
--
--   2. has average welfare equal to the welfare of the equilibrium.
--
--   Item 1 of Definition 4.7 is [the fact that equilibria are second-price sequences](p2m:theorem/05102d25-6b88-5e30-b7d9-1fdc6bf6aadb), and Item 2 is the hypothesis. For Item 3, the responsiveness condition (10), there are two cases. An autobidder at the cap $m_i=M$ has average multiplier $M\ge\min\{M,(1+cs)m_{{\rm safe},i}\}$. An autobidder below the cap has a binding RoS constraint, so its cumulative value equals its cumulative payment. Its value-to-payment ratio is then at most $1$, and the premise $r^{(\tau)}_i\ge 1+s$ of (10) never holds.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Theorem 4.9 (p. 22, proof pp. 34-36), completeness side; Definition 4.7 (p. 21) and Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **An equilibrium is a responsive learning sequence** (arXiv:2602.09110v1, Theorem 4.9,
completeness side, pp. 22 and 34-36). On an instance with at least one autobidder and no reserve
prices, let `(m, x)` be an autobidding equilibrium whose multipliers are at least the safe
multipliers `m_{safe,i}` (Item 2 of Definition 4.7). Repeating `(m, x)` for `T ≥ 1` rounds gives an
`(α, β, μ)`-approximate responsive learning sequence (Definition 4.7) for all `α, β ≥ 0`, whose
average welfare equals the welfare of the equilibrium. Responsiveness (10) holds because every
autobidder below the cap `M` has a binding RoS constraint, so its value-to-payment ratio never
exceeds `1`. -/
theorem equilibrium_responsive {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsafe : ∀ i, I.msafe μ i ≤ m i) :
    I.IsResponsive T α β μ (fun _ => m) (fun _ => x) ∧
      I.seqWelfare T (fun _ => x) = I.welfare x := by
  sorry

end AutobidInapprox
