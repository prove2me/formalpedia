-- Prove2me | Theorems.hex_db.hex_df.Thm_FourBlockIP_Thm2_nfold_value_midpoint_convex
-- name    : FourBlockIP.Thm2.nfold_value_midpoint_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:10:03.490058+00:00
-- url     : https://prove2.me/theorems/dbdfdd77-54ea-5f71-8f0d-d7b5458e1915
-- title:
--   Value functions of $n$-fold matrices are integer midpoint convex on residue classes (Koutecký–Lassota–Ligthart, proof of Theorem 2)
-- statement:
--   There is an absolute constant $c$ such that for all $r,s,\Delta\in\mathbb Z_{\ge0}$ there is an integer $M$ with
--
--   $$1\le M\le 2^{(c(\bar r+s)\Delta)^{\bar r(\bar r+s)}},\qquad \bar r=\max(r,1),$$
--
--   having the following property. Let $X\in\mathbb Z^{m\times N}$ be a matrix whose columns can be permuted so that the result belongs to the class $n\text{-fold}(r,s,\Delta)$ of $n$-fold matrices with $r$ linking rows, $s$ rows per block and entries bounded by $\Delta$ in absolute value. Let $f(x)=\sum_{j=1}^Nf_j(x_j)$ be separable convex with $f_j:\mathbb R\to\mathbb R\cup\{+\infty\}$, and assume that
--
--   $$\min\{f(x):Xx=b,\ x\in\mathbb Z^N\}$$
--
--   is finite for every $b\in\mathbb Z^m$. Then for every offset $r_0\in\mathbb Z^m$ the value function
--
--   $$h(z)=\inf\{f(x):Xx=r_0+Mz,\ x\in\mathbb Z^N\},\qquad z\in\mathbb Z^m,$$
--
--   is integer midpoint convex:
--
--   $$h(z)\le\tfrac12\big(h(z-p)+h(z+p)\big)\qquad\text{for all }z,p\in\mathbb Z^m .$$
--
--   In the proof of Theorem 2 this is applied to $X=[A,\ I]$, where $A$ stacks the blocks $B_1,\dots,B_n$ over the block-diagonal $D_1,\dots,D_n$; after a column permutation $[A,I]$ is an $n$-fold matrix. The statement verifies the convexity hypothesis of the framework (Lemma 7), so that the global variables can be optimized by a fixed-dimension convex minimization on each residue class modulo $M$.
--
--   **Formalization Note** Membership in $n\text{-fold}(r,s,\Delta)$ after permuting columns is expressed by a permutation $\sigma$ of the columns with $X\circ\sigma$ in the platform's `nfold r s delta` class. The bound on $M$ is the one of the platform statement of Lemma 5. The finiteness hypothesis is `EverywhereFinite`, as in the hypothesis of Lemma 7, and $h$ is read as a real-valued function via `EReal.toReal`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2: 'Note that [A, I] ∈ n-fold(r, s, Δ) (after permuting columns). ... Lemma 5 shows that [A, I] has the IDP after an M-dilation where M = 2^{O((r+s)Δ)^{r(r+s)}}. ... Lemma 4 shows that (5) is convex extensible on any line, which, in particular, implies that it is integer midpoint convex.' Uses Lemma 4 (Lig26 Prop. 7) and Lemma 5 (Lig26 Cor. 12) of the source.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace FourBlockIP.Thm2

open FourBlockIP.FPT

theorem nfold_value_midpoint_convex : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ, 0 < M ∧
    M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ {m N : ℕ} (X : Matrix (Fin m) (Fin N) ℤ) (σ : Equiv.Perm (Fin N)),
      (⟨m, N, X.submatrix id σ⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (r0 : Fin m → ℤ) (f : SepConvexExt N), EverywhereFinite X f →
        IntMidpointConvex (fun z => (valueFn X f r0 M z).toReal) := by sorry

end FourBlockIP.Thm2
