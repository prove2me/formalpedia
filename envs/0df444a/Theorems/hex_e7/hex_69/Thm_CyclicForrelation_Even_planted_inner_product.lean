-- Prove2me | Theorems.hex_e7.hex_69.Thm_CyclicForrelation_Even_planted_inner_product
-- name    : CyclicForrelation.Even.planted_inner_product
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T21:39:11.599926+00:00
-- url     : https://prove2.me/theorems/e769bbaa-2c13-5c8c-a12f-b6bc9970909a
-- title:
--   Telescoping in Construction 2: $\prod_{i<m}P_{t_i+t_{i+1}}D_{f_{2i+1}}=D_B$
-- statement:
--   Let $m\ge2$, shifts $t_1,\dots,t_{m-1}\in\mathbb F_2^n$ with $t_0=t_m=0$, sign functions $A_1,\dots,A_{m-1}$ and $B$ on $\mathbb F_2^n$. Put $g_j=A_j$ for $j<m$ and $g_m(y)=B(y)\prod_{j<m}A_j(y+t_j)$ (the odd-position oracles of Construction 2 with final sign $B$). Let $P_a(x,y)=[x=y+a]$. Then
--   $$\prod_{j=1}^{m}P_{t_{j-1}+t_j}\,D_{g_j}\;=\;D_B ,$$
--   with the product in increasing order of $j$.
--
--   This is the combinatorial heart of Proposition 3 and of Eq. (12). Entrywise, a nonzero path $x=x_0,x_1,\dots,x_m=y$ is forced to be $x_j=x+t_j$ because the shifts telescope. It closes up ($y=x$) since $t_m=0$, and its weight is $\prod_{j<m}A_j(x+t_j)\cdot g_m(x)=B(x)$, each $A_j$-factor appearing twice.
--
--   **Formalization Note** Indices are zero-based: factor $i$ uses the translation by `extendedShift t i + extendedShift t (i+1)` and the oracle at position $2i+1$ of `plantedTuple t A B`.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, Construction 2 (Eq. (8)), Proposition 3 (p. 10) and the proof of Theorem 4 (p. 11).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- For Construction 2 with final sign function B, the translations P_{T_i + T_{i+1}}
(T_0 = T_m = 0) interleaved with the odd-position oracles telescope to the diagonal D_B. -/
theorem planted_inner_product (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    ((List.finRange m).map (fun i : Fin m =>
        (Matrix.of fun x y : Cube n =>
          if x = y + (extendedShift t i.val + extendedShift t (i.val + 1)) then (1 : ℝ) else 0) *
          phaseOracle (plantedTuple t A B ⟨2 * i.val + 1, by have := i.isLt; omega⟩))).prod =
      phaseOracle B := by sorry

end CyclicForrelation.Even
