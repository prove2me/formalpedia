-- Prove2me | Theorems.hex_fd.hex_af.Thm_SqrtCDS_matrixWalsh
-- name    : SqrtCDS.matrixWalsh
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:29.154485+00:00
-- url     : https://prove2.me/theorems/fdaf0bab-1d5a-5342-ae10-2685ff38fe26
-- title:
--   Matrix Walsh bound
-- statement:
--   Let $x,y$ be independent uniform $n$-bit strings and write $H_{xy}=(-1)^{x\cdot y}$. Suppose $M_{xy}$ is a sum of $r$ tensor products $A_t(x)\otimes B_t(y)$ of complex square matrices on two nonzero finite-dimensional spaces. Let $I$ be the identity on the product space. For any square matrix $T$, let $\ell(T)$ be the sum of the square roots of its singular values divided by its dimension. There are absolute constants $c,\delta>0$ and $n_0$ such that for every $n\ge n_0$,
--
--   $$
--   \mathbb E_{x,y}\,\ell(M_{xy}-H_{xy}I)\le\delta
--   \quad\Longrightarrow\quad \log_2 r\ge c\sqrt n.
--   $$
--
--   The bound limits how closely a short sum of local matrix products can approximate the Walsh signs, regardless of the two matrix dimensions.
-- source:
--   Hexagon 2612.02818v1, §3.1, p. 4, Lemma 3, Eqs. (7), (8) and (10). https://hexagonmath.org/2612.02818v1 · Lean source https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L145-L160

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

theorem SqrtCDS.matrixWalsh : QuantumCDS.MatrixWalshBound := by sorry
