-- Prove2me | Theorems.hex_dd.hex_28.Thm_IDPDilation_block_value_separable
-- name    : IDPDilation.block_value_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:35.8258+00:00
-- url     : https://prove2.me/theorems/dd282bcd-3c47-5233-9758-d0ca0db7abaa
-- title:
--   The value function of a block-diagonal integer program is the sum of the block value functions
-- statement:
--   Let $A_1\in\mathbb Z^{m_1\times n_1}$ and $A_2\in\mathbb Z^{m_2\times n_2}$, and let
--
--   $$A=\begin{pmatrix}A_1&0\\0&A_2\end{pmatrix}\in\mathbb Z^{(m_1+m_2)\times(n_1+n_2)}$$
--
--   be their block-diagonal combination. Let $f_1,f_2$ be separable convex objectives with values in $\mathbb R\cup\{+\infty\}$, and let $f(x_1,x_2)=f_1(x_1)+f_2(x_2)$. For a separable convex $g$ and matrix $B$ write
--
--   $$h_{B,g,r,M}(z)=\inf\{g(x) : Bx=r+Mz,\ x\in\mathbb Z^n\}$$
--
--   for the value function (5)/(12). Assume both block value functions are finite on all right-hand sides, i.e. $\inf\{f_k(x_k) : A_kx_k=b_k,\ x_k\in\mathbb Z^{n_k}\}\in\mathbb R$ for every $b_k\in\mathbb Z^{m_k}$, $k=1,2$. Then for all $r_k,z_k\in\mathbb Z^{m_k}$ and $M\in\mathbb Z_{\ge0}$,
--
--   $$h_{A,f,(r_1,r_2),M}(z_1,z_2)=h_{A_1,f_1,r_1,M}(z_1)+h_{A_2,f_2,r_2,M}(z_2).$$
--
--   Applied repeatedly, this gives the decomposition used in the proof of Theorem 2 of [Lig26]: the value function of a block-diagonal system $\mathrm{diag}([D_1,I],\dots,[D_n,I])$ is the sum of the value functions of the individual blocks, so convex extensibility of each block (Theorem 1) transfers to the whole system, and subproblems decompose into independent block subproblems.
--
--   **Formalization Note** The value function is `FourBlockIP.FPT.valueFn` (an infimum in `EReal`) and finiteness is `EverywhereFinite`. The block structure of $A$ and the splitting $f=f_1\oplus f_2$ are given entrywise via `Fin.castAdd`/`Fin.natAdd`, and right-hand sides are concatenated with `Fin.append`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, p. 22, proof of Theorem 2 (two-stage stochastic IP): 'Since the value function in (12) is the sum of value functions for constraint matrices of the form [Di, I] ∈ {−∆, …, ∆}^{t×(s+t)}, Theorem 1 guarantees that (12) is convex extensible'; also used for 'An optimal solution to a subproblem of the form (13) can be found by independently solving the n subproblems corresponding to the diagonal blocks'. Value function as in (12) / (5) of the mission source.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem block_value_separable {m1 m2 n1 n2 : ℕ}
    (A1 : Matrix (Fin m1) (Fin n1) ℤ) (A2 : Matrix (Fin m2) (Fin n2) ℤ)
    (A : Matrix (Fin (m1 + m2)) (Fin (n1 + n2)) ℤ)
    (hA11 : ∀ i j, A (Fin.castAdd m2 i) (Fin.castAdd n2 j) = A1 i j)
    (hA12 : ∀ i j, A (Fin.castAdd m2 i) (Fin.natAdd n1 j) = 0)
    (hA21 : ∀ i j, A (Fin.natAdd m1 i) (Fin.castAdd n2 j) = 0)
    (hA22 : ∀ i j, A (Fin.natAdd m1 i) (Fin.natAdd n1 j) = A2 i j)
    (f1 : SepConvexExt n1) (f2 : SepConvexExt n2) (f : SepConvexExt (n1 + n2))
    (hf1 : ∀ j, f.coord (Fin.castAdd n2 j) = f1.coord j)
    (hf2 : ∀ j, f.coord (Fin.natAdd n1 j) = f2.coord j)
    (hfin1 : EverywhereFinite A1 f1) (hfin2 : EverywhereFinite A2 f2)
    (r1 z1 : Fin m1 → ℤ) (r2 z2 : Fin m2 → ℤ) (M : ℕ) :
    valueFn A f (Fin.append r1 r2) M (Fin.append z1 z2) =
      valueFn A1 f1 r1 M z1 + valueFn A2 f2 r2 M z2 := by sorry

end IDPDilation
