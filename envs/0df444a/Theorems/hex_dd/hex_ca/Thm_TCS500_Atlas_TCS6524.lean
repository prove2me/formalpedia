-- Prove2me | Theorems.hex_dd.hex_ca.Thm_TCS500_Atlas_TCS6524
-- name    : TCS500.Atlas.TCS6524
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:11.966306+00:00
-- url     : https://prove2.me/theorems/ddca51ae-441e-5bff-883e-bd4a6161e896
-- title:
--   Lang–Plaut problem (TCS-6524)
-- statement:
--   For every integer $K\geq2$, do there exist a finite integer $N(K)\geq1$ and a finite real constant $D(K)\geq1$ such that every $K$-doubling subset $X$ of real Hilbert space admits a map $F:X\to\mathbb R^{N(K)}$ satisfying
--
--   $$
--   \|x-y\|_2\leq\|F(x)-F(y)\|_2\leq D(K)\|x-y\|_2\qquad(x,y\in X)?
--   $$
--
--   It suffices to use the real Hilbert space $\ell_2=\{(x_i)_{i\geq1}:\sum_i x_i^2<\infty\}$, with norm $\|x\|_2=(\sum_i x_i^2)^{1/2}$. A doubling subset of any Hilbert space is separable and isometrically identifies with a subset of this space. Give $X\subseteq\ell_2$ the restricted Hilbert distance. It is $K$-doubling if, for every $x\in X$ and $r>0$, the closed ball $B_X(x,r)=\{y\in X:\|x-y\|_2\leq r\}$ is covered by at most $K$ closed balls $B_X(z,r/2)$ with centers $z\in X$. No boundedness, closedness, compactness or finiteness of $X$ is assumed. Empty sets and singletons cause no difficulty. The codomain has its ordinary Euclidean norm. The displayed lower inequality makes the map injective and fixes its arbitrary scale; without that normalization, distortion is the product of the Lipschitz constants of a map and its inverse on its image. The functions $N,D$ must be chosen before $X$, and may depend only on $K$, not on the number of points, diameter, aspect ratio or ambient Hilbert dimension. The embedding may be nonlinear and may be chosen separately for each $X$. There is no algorithm, continuity beyond the displayed bounds, or prescribed polynomial dependence on $K$ required. Distances themselves must be preserved within these factors; replacing them by a power smaller than one changes the target.
--
--   Prove the universal statement in Lean, or give a complete Lean-checked refutation with a fixed doubling bound for which no uniform pair of finite dimension and distortion bounds works. Equivalently, the qualitative Lang–Plaut formulation can be settled by proving that every doubling Hilbert subset has some finite-dimensional bi-Lipschitz embedding, or by exhibiting one that has none; the source proves the equivalence with the quantitative formulation. A restriction to linear maps, snowflaked distances, or bounds growing with the number of points does not resolve the question.
-- source:
--   TCS-6524, Lang–Plaut problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6524. Assaf Naor; Ofer Neiman Assouad’s theorem with dimension independent of the snowflaking, Section 1.1, Question 1; Theorem 1.2; Section 4 quantitative equivalence. https://web.math.princeton.edu/~naor/homepage%20files/assouad-N%28K%29.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean (Atlas500.B.tcs6524).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6524 :
    Atlas500.B.tcs6524 := by sorry
