-- Prove2me | Theorems.hex_dc.hex_c1.Thm_AutobidInapprox_existence_M_one
-- name    : AutobidInapprox.existence_M_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:21:40.178523+00:00
-- url     : https://prove2.me/theorems/dcc19d62-a0af-5a56-bf01-286ad8d67456
-- title:
--   Existence of autobidding equilibria when $M=1$: truthful bidding
-- statement:
--   This is a constructive special case of Proposition 2.4 (Filos-Ratsikas et al., 2024; Li and Tang, 2024), which asserts that an autobidding equilibrium always exists.
--
--   Let $I$ be a plain autobidding instance: no reserve prices or signals, nonnegative values $v_{ij}$, and at least one autobidder. Suppose the multiplier bound is $M=1$. For each item $j$ let $w(j)$ be an autobidder of highest value for $j$, so that $v_{ij}\le v_{w(j)j}$ for all $i$. Then
--   $$m_i=1\ \text{ for all } i,\qquad x_{ij}=\begin{cases}1&i=w(j),\\0&\text{otherwise},\end{cases}$$
--   is an autobidding equilibrium of $I$.
--
--   With $M=1$ the multipliers are forced to equal $1$, so autobidders bid their values truthfully, and maximal pacing is vacuous. Each item goes to a highest bidder, which pays the second-highest value, at most its own value. Hence every RoS constraint holds.
--
--   In this degenerate case the equilibrium attains the optimal welfare. All the inapproximability phenomena of the paper therefore rely on the multiplier range $[1,M]$ with $M>1$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.4 (p. 8), special case M = 1 of Definition 2.1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Existence of autobidding equilibria when `M = 1`** (a special case of Proposition 2.4 of
arXiv:2602.09110v1, p. 8). On a valid plain instance with at least one autobidder and multiplier
bound `M = 1`, truthful bidding `m ≡ 1` together with any allocation giving each item entirely to an
autobidder of highest value for it is an autobidding equilibrium. -/
theorem existence_M_one {N S : Type} [Fintype N] [Fintype S] [Nonempty N] [DecidableEq N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (hM : I.M = 1)
    (w : S → N) (hw : ∀ j i, I.val i j ≤ I.val (w j) j) :
    I.IsEquilibrium (fun _ => 1) (fun i j => if i = w j then 1 else 0) := by sorry

end AutobidInapprox
