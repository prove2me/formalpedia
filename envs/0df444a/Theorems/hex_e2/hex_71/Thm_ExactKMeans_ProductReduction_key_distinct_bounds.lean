-- Prove2me | Theorems.hex_e2.hex_71.Thm_ExactKMeans_ProductReduction_key_distinct_bounds
-- name    : ExactKMeans.ProductReduction.key_distinct_bounds
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:04.485175+00:00
-- url     : https://prove2.me/theorems/e271dd05-ecf3-55d9-b56a-4d093e0b9d0b
-- title:
--   Bounds for distinct-selector key positions (Lemma 17)
-- statement:
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\delta=N^{-5}$, the angle $\alpha$ and radius $r$ of the construction, $\beta=\arcsin\frac1{4a^2\sqrt b}$ and $\theta_i=\arcsin\frac{i+1}{a^2}$. In $\mathbb R^{2b+1}$ with standard frame $e_j,e_j^\perp$ ($j<b$) and axis $\hat e$, selector $i$ has origin $O_i=4(i+1)\hat e$, local frame vectors $E_{ij},E^\perp_{ij}$ and mean direction $\bar E^\perp_i$ (Definition 4). For a state $s$ write $\varphi(s)=2\big(s-\tfrac{t-1}2\big)\alpha$ and $\rho_i(j,s)=-\sin\varphi(s)\,E_{ij}+\cos\varphi(s)\,E^\perp_{ij}$.
--
--   A candidate is a pair of vertices $(i',j',s')$, $(i'',j'',s'')$ with $(i',j')$ of smaller color rank than $(i'',j'')$; then $i'\le i''$. Put $\Delta=i''-i'$.
--
--   Let $i'<i''$ and let $x$ satisfy the key equations (12)–(14) of the candidate for some sign. Then:
--
--   1. $x$ satisfies the key bounds: $\|x-\langle x,\hat e\rangle\hat e\|\le N^3(\delta+\Delta)$ and $\big|\langle x,\hat e\rangle-2(i'+1+i''+1)\big|\le\frac1N$;
--   2. $\|x\|\le N^3$;
--   3. $\|x-O_i\|\le 13a^2\sqrt b\,\Delta$ for $i\in\{i',i''\}$.
--
--   These are the bounds that Lemma 17 asserts in the distinct-selector case.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39): bounds in the case $i'<i''$

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem key_distinct_bounds (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
    (sg : Bool) (x : E p.d) (hx : KeyEquations p v sg x) :
    KeyBounds p v x ∧ ‖x‖ ≤ (p.N : ℝ) ^ 3 ∧
    ∀ i, (i = v.1.1.1.1 ∨ i = v.1.2.1.1) →
      ‖x - origin p i‖ ≤ 13 * (p.a : ℝ) ^ 2 * Real.sqrt p.b * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) := by
  sorry

end ExactKMeans.ProductReduction
