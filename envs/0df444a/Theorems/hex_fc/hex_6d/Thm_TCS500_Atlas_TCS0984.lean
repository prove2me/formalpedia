-- Prove2me | Theorems.hex_fc.hex_6d.Thm_TCS500_Atlas_TCS0984
-- name    : TCS500.Atlas.TCS0984
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:56.965144+00:00
-- url     : https://prove2.me/theorems/fc6dd7db-eada-5985-977b-c77ff25a5762
-- title:
--   Optimal measurements and near-linear decoding for universal ℓ₂/ℓ₁ sparse recovery (TCS-0984)
-- statement:
--   Do there exist absolute constants $C,B>0$, $a\geq0$, and a deterministic recovery scheme such that, for every $n\geq1$ and $1\leq k\leq n$, one fixed matrix $A_{n,k}\in\mathbb R^{m\times n}$ with $m\leq Bk\log_2(en/k)$ permits recovery from $A_{n,k}x$ in at most $Bn\log_2^a(n+2)$ operations, with
--
--   $$
--   \|x-\widehat x\|_2\leq \frac{C}{\sqrt{k}}\min_{z:\,|\operatorname{supp}(z)|\leq k}\|x-z\|_1
--   $$
--
--    simultaneously for every $x\in\mathbb R^n$?
--
--   The support of a vector is the set of its nonzero coordinates; a vector is $k$-sparse if its support has size at most $k$. The norms are $\|v\|_1=\sum_i|v_i|$ and $\|v\|_2=(\sum_i v_i^2)^{1/2}$. The minimum in the statement is the sum of absolute values outside the $k$ largest-magnitude coordinates of $x$; ties may be broken arbitrarily. The decoder receives $n,k$, the exact real measurement vector $y=A_{n,k}x$, and read-only access to the fixed description of the scheme. It receives neither $x$ nor its support, and must output all $n$ coordinates of $\widehat x$. The output need not itself be sparse. Measurements are linear and selected independently of the unknown signal. We use the real-arithmetic model: real addition, subtraction, multiplication, division by a nonzero number, square root of a nonnegative number, comparison, and access to an addressed stored entry each cost one operation; ordinary integer index operations cost one as well. The decoder is one fixed algorithm, with polynomial-size read-only advice depending only on $n,k$, including the matrix and any preprocessing data. Reading advice is charged. Advice generation and forming the original measurement vector are outside the requested decoding bound. No polynomial-time explicit matrix construction is required. Once the scheme is fixed its decoder is deterministic and the guarantee holds for all real signals; a matrix chosen by the probabilistic method is admissible only if a single fixed choice works for all signals. Constants, the polynomial advice exponent and the decoding exponent are independent of $n,k,x$. Measurements are noiseless; no additional post-measurement perturbation is included.
--
--   Give a complete Lean-checked construction or existence proof of a scheme meeting both resource bounds and the universal mixed-norm error guarantee in the specified arithmetic model, or prove that no such scheme exists. A guarantee holding with high probability separately for each input, an ℓ₁/ℓ₁ error bound, or optimal row count with slower decoding is insufficient.
-- source:
--   TCS-0984, Optimal measurements and near-linear decoding for universal ℓ₂/ℓ₁ sparse recovery, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0984. Piotr Indyk Sublinear.info, Problem 24: mixed-norm guarantee, row bound and decoding bound. https://sublinear.info/index.php?title=Open_Problems:24. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Arithmetic.lean (AtlasA.Arith.TCS0984).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS0984 :
    AtlasA.Arith.TCS0984 := by sorry
