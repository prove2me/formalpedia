-- Prove2me | Theorems.hex_fe.hex_2b.Thm_Cycbp_pd_runTime_ge
-- name    : Cycbp.pd_runTime_ge
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:44:54.203573+00:00
-- url     : https://prove2.me/theorems/fe2b9eb0-0618-5d3a-8040-08b708fbde11
-- title:
--   The $C_k$-process on $P^\Delta_\ell$ runs for at least $r$ rounds ($k$ even)
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`). The running time $\tau_k(G)$ (`runTime k G`) is the least $i$ with $G_i=G_{i+1}$.
--
--   Let $k\ge 4$ be even, $\ell\ge k^2$, $r\ge 2$, and suppose
--   $$
--   2\ell+k^2=(k-1)^{r-1}+5k-5 .
--   $$
--   Then
--   $$
--   r\le \tau_k\bigl(P^\Delta_\ell\bigr).
--   $$
--
--   This is the lower bound for the explicit graph $P^\Delta_\ell$ in the even case of Theorem 1.2 of Fabian, Morris and Szabó; with $\ell$ chosen as a function of $n$ and the graph padded by isolated vertices, it yields the even-case lower bound $M_{C_k}(n)\ge\lceil\log_{k-1}(2n+k^2-5k)\rceil$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

namespace Cycbp

theorem pd_runTime_ge {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    r ≤ runTime k (PD ℓ) := by sorry

end Cycbp
